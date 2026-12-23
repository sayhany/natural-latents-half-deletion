import Solution.Arms.Exclusion
import Solution.Arms.Outside

/-!
# Counting bits on the omitted part of an arm

The original law has the same hit probability in every position of
an arm. Every retained nonzero word has at least one hit.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

variable {n m : ℕ} (L : Layout n m) (b : Bool)
  {β : Type} [DecidableEq β] (g : Cube n → β)

lemma bit_mass_arm {i : Fin n} (hi : i ∈ (L.block b).1) : marg (law L) i 1 = margin L.t := by
  have h := hit_one L (singleton_subset_iff.mpr hi)
  rw [card_singleton,pow_one] at h
  rw [← h,marg,push,push,sum_filter,sum_filter]
  apply sum_congr rfl
  intro x _
  simp only [hit,coordinateView,decide_eq_true_eq,ne_eq,mask_eq,mem_singleton,
    forall_eq]
  have h' : ∀ j : Bit, j = 1 ↔ j ≠ 0 := by decide
  simp only [h',ne_eq]

lemma rest_support {x : Cube n} (hx : rest L g b x ≠ 0) :
    x ≠ 0 ∧ inside L b x := by
  have hh : removed L g b x = true ∧ law L x ≠ 0 := by
    unfold rest cut at hx
    split at hx
    · exact ⟨by assumption,hx⟩
    contradiction
  have hm := (Bool.and_eq_true _ _ |>.mp hh.1).2
  obtain ⟨c,hc⟩ := support_law L hh.2
  have he : c = b := by
    by_contra h
    have ha : b = !c := by cases c <;> cases b <;> simp_all
    rw [ha,mark_other L hc] at hm
    contradiction
  subst c
  rw [mark_own L hc,decide_eq_true_eq] at hm
  exact ⟨hm,hc⟩

def armBits (S : Finset (Fin n)) (x : Cube n) := ∑ i ∈ S, if x i = 0 then (0:ℝ) else 1

lemma arm_total :
    (∑ x, law L x * armBits (L.block b).1 x) = m * margin L.t := by
  have he (i : Fin n) : (∑ x, law L x * (if x i = 0 then 0 else 1)) = marg (law L) i 1 := by
    rw [marg,push,sum_filter]
    apply sum_congr rfl
    intro x _
    unfold coordinateView
    generalize x i = j; fin_cases j <;> simp
  simp only [armBits,mul_sum]
  rw [sum_comm]
  simp_rw [he]
  rw [sum_congr rfl (fun i hi => bit_mass_arm L b hi),sum_const,nsmul_eq_mul,(L.block b).property]

lemma saved_hit (x : Cube n) (hx : mark L b x = true) :
    1 ≤ armBits (L.block b).1 x := by
  simp only [mark,deletedBlockView,decide_eq_true_eq,ne_eq,mask_eq,not_forall] at hx
  obtain ⟨i,hi,ht⟩ := hx
  unfold armBits
  apply le_trans _ (single_le_sum (f := fun i => if x i = 0 then (0:ℝ) else 1)
    (fun i _ => by split <;> norm_num) hi)
  simp [ht]

lemma rest_hits : hits (rest L g b) + amount L g b ≤ m * margin L.t := by
  rw [← arm_total L b,hits,amount,push,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have he : rest L g b x * loadBits x = rest L g b x * armBits (L.block b).1 x := by
    by_cases hx : rest L g b x = 0
    · simp [hx]
    have hs := (rest_support L b g hx).2
    congr 1
    exact (sum_subset (subset_univ _) (fun i _ hi => if_pos (hs i hi))).symm
  rw [he]
  have hn : 0 ≤ armBits (L.block b).1 x := sum_nonneg fun _ _ => by split <;> norm_num
  have hp := (law_pmf L).nonneg x
  by_cases hm : mark L b x = true
  · by_cases hx : g x = g 0
    · simpa [originCell,rest,cut,removed,separate,hx,hm] using le_mul_of_one_le_right hp
        (saved_hit L b x hm)
    simp [originCell,rest,cut,removed,separate,hx,hm]
  simpa [rest,cut,removed,hm] using mul_nonneg hp hn

end
end Solution.Arms
