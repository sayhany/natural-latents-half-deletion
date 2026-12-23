import Solution.Coupling.Direct

/-!
# Refining the stochastic cells before fixing the seed

The clipping law controls both directions of conditional information.
We run entropy-penalized rounding in its cells. Only the positive
entropy terms need to be averaged over the deterministic maps. The
negative term is controlled by conditioning further on the test draw.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Replicas
noncomputable section

variable {n m : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Inhabited α]
  {p : Source n α → ℝ} (V : NLatent p) (g : Plan V)
  {r : (Source n α → Label V) → ℝ}

variable {U : Space V → V.ι} (hU : Selected V g U)

include hU in
omit [Inhabited α] in
lemma information_balance :
    loss V g U - side V g U =
      condH (X V) (C V) (experiment V g) - condH Prod.snd Prod.fst V.joint := by
  have he : condH (X V) U (experiment V g) = condH Prod.snd Prod.fst V.joint :=
    observer V g hU Prod.snd Prod.fst
  rw [← he,entropy_gap (experiment_pmf V g)]
  rfl

include hU in
omit [Inhabited α] in
lemma stochastic_input :
    Rounding.inCell (experiment V g) (X V) U (C V) ≤
      conditionalTC V + loss V g U + side V g U := by
  have hp := experiment_pmf V g
  have h (i : Fin n) :
      condH (fun w => X V w i) (fun w => (U w,C V w)) (experiment V g) ≤
      condH (fun w => w.2 i) Prod.fst V.joint := by
    have hs := condH_equiv_cond hp (fun w => X V w i)
      (fun w => (C V w,U w)) (Equiv.prodComm _ _)
    exact hs.le.trans ((condH_pair_condition_le hp _ (C V) U).trans_eq
      (observer V g hU (fun z => z.2 i) Prod.fst))
  have hl : loss V g U = condH (X V) (C V) (experiment V g) -
      condH (X V) (fun w => (U w,C V w)) (experiment V g) :=
    (condMI_comm hp _ _ _).trans (condMI_eq_condH_sub_pair hp _ _ _)
  rw [Rounding.inCell,conditionalTC]
  linarith only [sum_le_sum (s := univ) fun i _ => h i,hl,information_balance V g hU]

variable (u : Label V → Source n α → Source n α)

def positiveTerms (f : Source n α → Label V) :=
  2 * condH (fun z => u (f z.2) z.2) (fun z => f z.2) V.joint +
    ∑ i, condH (fun z => z.2 i) (fun z => (u (f z.2) z.2,f z.2)) V.joint

def refineOutput :=
  Rounding.outCell (experiment V g) (X V) (fun w => u (C V w) (X V w)) (C V)

omit [Inhabited α] in
lemma positive_mean (hr : IsPMF r) (he : ∀ x, push (fun f => f x) r = channel V g x) :
    ∑ f, r f * positiveTerms V u f ≤
      refineOutput V g u + condH (X V) (C V) (experiment V g) := by
  simp only [positiveTerms,mul_add,mul_left_comm (r _) (2:ℝ),sum_add_distrib,
    ← mul_sum (a := (2:ℝ)),refineOutput,Rounding.outCell,sub_add_cancel]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (average V g hr he (fun z => u z.1 z.2.2) Prod.fst)
      zero_le_two
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun i _ => average V g hr he (fun z => z.2.2 i)
    (fun z => (u z.1 z.2.2,z.1))

variable [Nonempty (DeletionSet n m)]

lemma refine_map (f : Source n α → Label V) :
    deletionMaxT (m := m) p ≤ positiveTerms V u f - condH Prod.snd Prod.fst V.joint +
      worstFor m V + 2 * extra V f := by
  let d := fun x => u (f x) x
  let code := fun x => (d x,f x)
  have hh (S : DeletionSet n m) :
      condH code (survivorBlockView S) p ≤ condH d f p + (worstFor m V + extra V f) :=
    (joint_recover V.base_isPMF d f (survivorBlockView S)).trans
      (add_le_add_right (hard_recovery_charge V f S) _)
  have hs := sup'_le univ_nonempty (fun S : DeletionSet n m => condH code (survivorBlockView S) p)
    (fun S _ => hh S)
  have hx := negative V f
  apply (any_code (m := m) V.base_isPMF code).trans
  have he : positiveTerms V u f - condH Prod.snd (fun z => f z.2) V.joint =
      nCondTC (fun i => coordinateView (alpha := α) i) p code + condH d f p :=
    Replicas.output_eq V.base_isPMF V f d
  unfold deletionMaxHardScore
  linarith only [he,hx,hs]

include hU in
theorem refine_average :
    deletionMaxT (m := m) p ≤ worstFor m V + 4.6 * conditionalTC V +
      7.6 * loss V g U + 3.6 * side V g U + 4 * leak V g + 2 * (separation V g + 2 * discrepancy V g) := by
  obtain ⟨r,hr,he,hcost⟩ := choose_maps V g
  obtain ⟨u,hu⟩ := Rounding.conditional_round (experiment_pmf V g) (X V) U (C V)
  have hb : refineOutput V g u ≤ 4.6 * (conditionalTC V + loss V g U + side V g U) +
      2 * loss V g U :=
    hu.trans (add_le_add_left (mul_le_mul_of_nonneg_left (stochastic_input V g hU) (by norm_num)) _)
  have hh := mean_le hr _ (refine_map (m := m) V u)
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,one hr,one_mul,
    mul_left_comm (r _) (2:ℝ),← mul_sum (a := (2:ℝ))] at hh
  change (∑ f, r f * extra V f) ≤ _ at hcost
  linarith only [hh,hb,hcost,positive_mean V g u hr he,information_balance V g hU]

end
end Solution.Coupling
