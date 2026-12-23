import Solution.Arms.Fibre
import Solution.Coupling.Information
import Solution.Rounding.Entropy

/-!
# The cost of separating one part of the law

On a part selected by a binary indicator Z, a hard code g must pay
for the mutual information of two tests U and V. The part of that
information it destroys is bounded by the entropy of the code there.
The extra cost for conditioning on Z is at most H(Z | g).
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section


variable {Ω β : Type} [Fintype Ω] [DecidableEq Ω] [Fintype β] [DecidableEq β]
  {p : Ω → ℝ} (hp : IsPMF p) (U V : Ω → Bool) (g : Ω → β) (Z : Ω → Bool)

include hp

omit [DecidableEq Ω] in
lemma charge_info : MI U V p ≤ condMI U V g p + Hvar g p := by
  have h := MI_le_of_comp hp V (fun x => (g x,U x)) Prod.snd
  rw [MI_comm hp V _,MI_comm hp V,MI_pair_left hp] at h
  exact h.trans ((add_le_add_left (MI_le_Hvar hp g V) _).trans_eq (add_comm _ _))

omit [DecidableEq Ω] in
lemma extra_flag :
    condMI U V (fun x => (g x,Z x)) p ≤ condMI U V g p + condH Z g p := by
  have h := Coupling.interchange hp U Z V g
  rw [Coupling.cond_swap hp U Z g V,condMI_comm hp U Z (fun x => (V x,g x))] at h
  have ht := (condMI_le_condH_left hp Z U (fun x => (V x,g x))).trans
    (condH_pair_condition_le hp Z V g)
  linarith only [h,ht,condMI_nonneg hp U Z g]

lemma part_information :
    push Z p true * condMI U V g (Rounding.slice p Z true) ≤
      condMI U V (fun x => (g x,Z x)) p := by
  rw [show condMI U V (fun x => (g x,Z x)) p =
      ∑ z, push Z p z * condMI U V g (Rounding.slice p Z z) by
    rw [condMI_eq_condH_sub_pair hp,
      show condH U (fun x => (V x,g x,Z x)) p = condH U (fun x => ((V x,g x),Z x)) p from
        condH_equiv_cond hp U (fun x => ((V x,g x),Z x)) (Equiv.prodAssoc _ _ _),
      Rounding.conditional_twice hp,Rounding.conditional_twice hp]
    simp only [condMI_eq_condH_sub_pair (Rounding.slice_pmf hp Z _),mul_sub,sum_sub_distrib]]
  exact single_le_sum (fun z _ => mul_nonneg ((isPMF_push hp).nonneg z)
    (condMI_nonneg (Rounding.slice_pmf hp Z z) _ _ _)) (mem_univ true)

lemma part_transfer :
    MI U V (cut p Z true) ≤ condMI U V g p + condH Z g p + Hvar g (cut p Z true) := by
  have he : cut p Z true = fun x => push Z p true * Rounding.slice p Z true x :=
    funext fun x => (Rounding.slice_mul hp Z true x).symm
  have hn := (isPMF_push (f := Z) hp).nonneg true
  have hs := Rounding.slice_pmf hp Z true
  rw [he,MI_smul hs.isFinMeas _ _ hn,Hvar,push_smul,H_smul (isFinMeas_push hs.nonneg) hn]
  apply (mul_le_mul_of_nonneg_left (charge_info hs U V g) hn).trans
  rw [mul_add]
  exact add_le_add_left ((part_information hp U V g Z).trans (extra_flag hp U V g Z)) _
end
end Solution.Arms
