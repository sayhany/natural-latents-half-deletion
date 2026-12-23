import Solution.Coupling.Averaging
import Solution.Linear

/-!
# Charging the conditional entropies of the coordinates

For the positive terms, average over the race and compare with the
selected member of the pair. For the negative term and recovery,
condition on the test draw. The gain from this extra conditioning
pays the full information cost of one coordinate.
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
lemma observer {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (Y : V.ι × Source n α → β) (Z : V.ι × Source n α → γ) :
    condH (fun w => Y (U w,X V w)) (fun w => Z (U w,X V w)) (experiment V g) =
      condH Y Z V.joint := by
  rw [← hU.law,condH_push_source]
  rfl

omit [Inhabited α] in
lemma negative (f : Source n α → Label V) :
    condH Prod.snd Prod.fst V.joint - extra V f ≤ condH Prod.snd (fun z => f z.2) V.joint := by
  rw [extra,← deterministic_chain V.joint_isPMF Prod.snd Prod.fst f]
  exact (condH_equiv_cond V.joint_isPMF Prod.snd
    (fun z => (z.1,f z.2)) (Equiv.prodComm _ _)).le.trans
    (condH_pair_condition_le V.joint_isPMF Prod.snd Prod.fst (fun z => f z.2))

def coordinates (j : Fin n) (f : Source n α → Label V) :=
  condH (fun z => z.2 j) Prod.fst V.joint +
    ∑ i ∈ univ.erase j, condH (fun z => z.2 i) (fun z => f z.2) V.joint

omit [Inhabited α] in
lemma pay_one (j : Fin n) (f : Source n α → Label V) :
    condH (fun z => z.2 j) (fun z => f z.2) V.joint - condH Prod.snd (fun z => f z.2) V.joint ≤
      condH (fun z => z.2 j) Prod.fst V.joint - condH Prod.snd Prod.fst V.joint + extra V f := by
  have hp := V.joint_isPMF
  have h := process hp Prod.fst Prod.snd (fun z => f z.2) (fun x => x j)
  rw [condMI_comm hp,condMI_comm hp Prod.fst,condMI_eq_condH_sub_pair hp,
    condMI_eq_condH_sub_pair hp] at h
  have ht := condH_pair_condition_le hp (fun z => z.2 j) (fun z => f z.2) Prod.fst
  have hu := (condH_equiv_cond hp (fun z => z.2 j) (fun z => (f z.2,z.1))
    (Equiv.prodComm _ _)).trans_le ht
  have he := (condH_equiv_cond hp Prod.snd (fun z => (f z.2,z.1))
    (Equiv.prodComm _ _)).trans (deterministic_chain hp Prod.snd Prod.fst f)
  change condH (fun z => z.2 j) (fun z => (z.1,f z.2)) V.joint ≤
    condH (fun z => z.2 j) Prod.fst V.joint at hu
  change condH Prod.snd (fun z => (z.1,f z.2)) V.joint =
    condH Prod.snd Prod.fst V.joint - extra V f at he
  linarith only [hu,h,he]

include hU in
omit [Inhabited α] in
lemma mean_coord (j : Fin n) (hr : IsPMF r) (he : ∀ x, push (fun f => f x) r = channel V g x) :
    ∑ f, r f * coordinates V j f ≤
      conditionalTC V + condH Prod.snd Prod.fst V.joint + ((n:ℝ)-1) * loss V g U := by
  have hp := experiment_pmf V g
  have hi (i : Fin n) : (∑ f, r f * condH (fun z => z.2 i) (fun z => f z.2) V.joint) ≤
      condH (fun z => z.2 i) Prod.fst V.joint + loss V g U := by
    apply (average V g hr he (fun z => z.2.2 i) Prod.fst).trans
    have h : condH (fun w => X V w i) U (experiment V g) =
        condH (fun z => z.2 i) Prod.fst V.joint := observer V g hU (fun z => z.2 i) Prod.fst
    change condH (fun w => X V w i) (C V) (experiment V g) ≤ _
    rw [← h,← sub_le_iff_le_add',entropy_gap hp]
    exact (sub_le_self _ (condMI_nonneg hp _ _ _)).trans (process hp U (X V) (C V) (fun x => x i))
  simp only [coordinates,mul_add,mul_sum,conditionalTC,sub_add_cancel,sum_add_distrib,← sum_mul,
    one hr,one_mul]
  rw [sum_comm,← add_sum_erase _ _ (mem_univ j)]
  have hh := sum_le_sum (s := univ.erase j) fun i _ => hi i
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt)
  rw [sum_add_distrib,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sub hn,Nat.cast_one] at hh
  linarith only [hh]

variable [Nonempty (DeletionSet n m)]

lemma direct_map (j : Fin n) (f : Source n α → Label V) :
    deletionMaxT (m := m) p ≤ coordinates V j f - condH Prod.snd Prod.fst V.joint +
      worstFor m V + 2 * extra V f := by
  have hs := sup'_le univ_nonempty (fun D : DeletionSet n m => condH f (survivorBlockView D) p)
    (fun D _ => hard_recovery_charge V f D)
  have hi (i : Fin n) : condH (fun z => z.2 i) (fun z => f z.2) V.joint =
      condH (coordinateView i) f p := cond_lift V (coordinateView i) f
  have hh : condH Prod.snd (fun z => f z.2) V.joint = condH (fun z => z) f p := cond_lift V id f
  have ht := pay_one V j f
  rw [hh,hi] at ht
  apply (any_code (m := m) V.base_isPMF f).trans
  simp only [deletionMaxHardScore,nCondTC,coordinates,hi]
  rw [← add_sum_erase _ _ (mem_univ j)]
  linarith only [hs,ht]

include hU in
theorem direct_average (j : Fin n) :
    deletionMaxT (m := m) p ≤ conditionalTC V + worstFor m V +
      ((n:ℝ)-1) * loss V g U + 4 * leak V g + 2 * (separation V g + 2 * discrepancy V g) := by
  obtain ⟨r,hr,he,hcost⟩ := choose_maps V g
  have hh := mean_le hr _ (direct_map (m := m) V j)
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,one hr,one_mul,
    mul_left_comm (r _) (2:ℝ),← mul_sum (a := (2:ℝ))] at hh
  change (∑ f, r f * extra V f) ≤ _ at hcost
  linarith only [hh,hcost,mean_coord V g hU j hr he]

end
end Solution.Coupling
