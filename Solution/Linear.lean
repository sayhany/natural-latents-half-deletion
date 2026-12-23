import Solution.Quadratic
import Solution.Rounding.Entropy

/-!
# A linear upper bound for one deletion

Start with the one-sided code obtained from posterior replicas. Refine
each code cell by the entropy-penalized rounding theorem. The budget
inside the cells is at most the original conditional total correlation
plus the two errors in the one-sided theorem. Both errors are thereby
charged with dimension-independent coefficients.
-/

namespace Solution.Replicas
open stoch_to_det FiniteInfo Finset Solution.Rounding
noncomputable section

section Chain

variable {Ω β γ ι : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
    {m : Ω → ℝ}

lemma deterministic_chain (hm : IsPMF m) (X : Ω → β) (A : Ω → γ) (f : β → ι) :
    condH X (fun w => (f (X w), A w)) m = condH X A m - condH (fun w => f (X w)) A m := by
  let G := fun w => f (X w)
  have he := condMI_comm hm X G A
  rw [condMI_eq_condH_sub_pair hm, condMI_eq_condH_sub_pair hm,
    condH_function_of_condition_zero hm G (fun w => (X w, A w)) (fun z => f z.1) (fun _ => rfl)]
    at he
  unfold G at he
  linarith only [he]

lemma joint_recover (hm : IsPMF m) (D : Ω → β) (G : Ω → γ) (S : Ω → ι) :
    condH (fun w => (D w, G w)) S m ≤ condH D G m + condH G S m := by
  rw [chain hm]
  apply add_le_add_left
  exact (condH_equiv_cond hm D (fun w => (S w,G w)) (Equiv.prodComm _ _)).le.trans
    (condH_pair_condition_le hm D S G)

end Chain

variable {n : ℕ} {α β γ : Type} [Fintype α] [DecidableEq α] [Inhabited α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] {p : Source n α → ℝ}

lemma input_le (V : NLatent p) (g : Source n α → β) :
    inCell V.joint Prod.snd Prod.fst (fun w => g w.2) ≤
      conditionalTC V + lost V g + extra V g := by
  let A := fun w : V.ι × Source n α => w.1
  let X := fun w : V.ι × Source n α => w.2
  let G := fun w => g (X w)
  have hm := V.joint_isPMF
  have hd (i : Fin n) : condH (fun w => X w i) (fun w => (A w, G w)) V.joint ≤
      condH (fun w => X w i) A V.joint :=
    (condH_equiv_cond hm (fun w => X w i) (fun w => (G w, A w)) (Equiv.prodComm _ _)).le.trans
      (condH_pair_condition_le hm _ G A)
  have hs := sum_le_sum (s := univ) fun i _ => hd i
  have hl : lost V g = condH X G V.joint - condH X (fun w => (A w, G w)) V.joint :=
    (condMI_comm hm A X G).trans (condMI_eq_condH_sub_pair hm X A G)
  have he : condH X (fun w => (A w, G w)) V.joint = condH X A V.joint - extra V g :=
    (condH_equiv_cond hm X (fun w => (G w,A w)) (Equiv.prodComm _ _)).trans
      (deterministic_chain hm X A g)
  change condH X G V.joint + (∑ i, condH (fun w => X w i) (fun w => (A w, G w)) V.joint)
      - 2 * condH X (fun w => (A w, G w)) V.joint ≤
    ((∑ i, condH (fun w => X w i) A V.joint) - condH X A V.joint) + lost V g + extra V g
  linarith only [hs,hl,he]

lemma output_eq (hp : IsPMF p) (V : NLatent p) (g : Source n α → β) (d : Source n α → γ) :
    outCell V.joint Prod.snd (fun w => d w.2) (fun w => g w.2) =
      nCondTC (fun i => coordinateView (alpha := α) i) p (fun x => (d x, g x)) + condH d g p := by
  have hi (i : Fin n) :
      condH (fun w : V.ι × Source n α => w.2 i) (fun w => (d w.2, g w.2)) V.joint =
      condH (coordinateView i) (fun x => (d x,g x)) p :=
    cond_lift V (coordinateView i) (fun x => (d x,g x))
  have hf : condH Prod.snd (fun w => g w.2) V.joint = condH id g p := cond_lift V id g
  have hd : condH id (fun x => (d x,g x)) p = condH id g p - condH d g p :=
    deterministic_chain hp id g d
  unfold outCell nCondTC
  simp only [hi, hf, cond_lift V d g]
  change _ = ((∑ i, condH (coordinateView i) (fun x => (d x,g x)) p) -
    condH id (fun x => (d x,g x)) p) + condH d g p
  rw [hd]
  ring

section ArbitraryBudget
variable {m : ℕ} [Nonempty (DeletionSet n m)]

theorem refine_code (hp : IsPMF p) (V : NLatent p) (g : Source n α → β) :
    deletionMaxT (m := m) p ≤
      4.6 * (conditionalTC V + lost V g + extra V g) + 2 * lost V g + worstFor m V + extra V g := by
  obtain ⟨f,hf⟩ := conditional_round V.joint_isPMF Prod.snd Prod.fst (fun w => g w.2)
  let d := fun x => f (g x) x
  let code := fun x => (d x, g x)
  have he : nCondTC (fun i => coordinateView (alpha := α) i) p code + condH d g p ≤
      4.6 * (conditionalTC V + lost V g + extra V g) + 2 * lost V g :=
    (output_eq hp V g d).symm.le.trans
      (hf.trans (add_le_add_left (mul_le_mul_of_nonneg_left (input_le V g) (by norm_num)) _))
  have hr (D : DeletionSet n m) :
      condH code (survivorBlockView D) p ≤ condH d g p + (worstFor m V + extra V g) :=
    (joint_recover hp d g (survivorBlockView D)).trans
      (add_le_add_right (hard_recovery_charge V g D) _)
  have hm := sup'_le univ_nonempty (fun D : DeletionSet n m =>
    condH code (survivorBlockView D) p) (fun D _ => hr D)
  apply (any_code (m := m) hp code).trans
  unfold deletionMaxHardScore
  linarith only [he, hm]

end ArbitraryBudget

variable [Nonempty (DeletionSet n 1)]

lemma linear_per_latent (hp : IsPMF p) (hn : 1 ≤ n) (V : NLatent p) :
    deletionMaxT (m := 1) p ≤ (350000 * n) * V.deletionMaxScore (m := 1) := by
  obtain ⟨g,hg⟩ := V.exists_hardCode_oneSided
  rw [NVarTwoVariableInput.oneSidedFactor_eq] at hg
  have ht : 0 ≤ conditionalTC V := V.deletionConditionalTC_nonneg
  have hx : 0 ≤ extra V g := condH_nonneg V.joint_isPMF _ _
  have hl : 0 ≤ lost V g := condMI_nonneg V.joint_isPMF _ _ _
  have hw : 0 ≤ worst V := by
    let D : DeletionSet n 1 := Classical.choice inferInstance
    exact (condMI_nonneg V.joint_isPMF _ _ _).trans (le_sup' (cost V) (mem_univ D))
  have he : lost V g + extra V g ≤ 194 * ((n - 1 : ℝ) * conditionalTC V + n * worst V) :=
    hg.trans (mul_le_mul_of_nonneg_left (defect_le hn V) (by norm_num))
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply (refine_code (m := 1) hp V g).trans
  change _ ≤ (350000 * n) * (conditionalTC V + worst V)
  linarith only [he, ht, hl, hw, hx, mul_le_mul_of_nonneg_right h₁ (add_nonneg ht hw)]

/-- The one-deletion constant is at most linear, for every finite alphabet. -/
theorem linear_upper (hp : IsPMF p) (hn : 1 ≤ n) :
    deletionMaxT (m := 1) p ≤ (350000 * n) * deletionMaxTau (m := 1) p := by
  let : Nonempty (NLatent p) := ⟨NLatent.const hp⟩
  rw [deletionMaxTau, Real.mul_iInf_of_nonneg (by positivity : 0 ≤ 350000 * (n:ℝ))]
  exact le_ciInf (linear_per_latent hp hn)

end
end Solution.Replicas
