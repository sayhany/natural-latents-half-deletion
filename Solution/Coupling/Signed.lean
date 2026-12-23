import Solution.Coupling.Signs
import Solution.Coupling.Shortfall

/-!
# Variation from the covariance with ordered signs

The two orders of the endpoints contribute opposite signs. The
three-draw probabilities cancel and the two edge terms recover the
absolute difference between the transition probabilities.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Real
open Rounding (δ)
noncomputable section
open Ordered

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ} (V : NLatent p)

omit [DecidableEq Ω] in
lemma signed_covariance (s : V.ι → V.ι → V.ι → ℝ) :
    (∑ a, ∑ x, V.joint (a,x) * pairSum (draw V x) (row V a) (s a)) =
    ∑ a, ∑ b, ∑ c, (triple V a b c - edge V a b * row V a c)*s a b c := by
  apply sum_congr rfl
  intro a _
  simp only [pairSum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [covariance,sum_mul]
  exact sum_congr rfl fun x _ => by ring

lemma signed_eq :
    (∑ a, ∑ x, V.joint (a,x) * signedRow (row V) (draw V x) a) = 2 * variation V := by
  simp only [signedRow,mul_add,sum_add_distrib,signed_covariance V (forward (row V)),
    signed_covariance V (backward (row V))]
  conv_lhs => rhs; rw [sum_comm]
  simp only [variation,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [tvDist,← mul_div_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    mul_sum]
  apply sum_congr rfl
  intro c _
  rw [triple_comm V b a,edge_comm V b a]
  unfold forward backward flag
  split
  · rename_i h
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rename_i h
  rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
  ring

theorem ordered_variation : variation V ≤ 1.951 * log 2 * V.replicaDefect := by
  have h (x : Ω) :
      (∑ a, V.joint (a,x)*signedRow (row V) (draw V x) a) ≤
      3.902 * log 2 * ∑ a, V.joint (a,x)*KL (draw V x) (row V a) := by
    by_cases hx : p x = 0
    · simp [joint_draw,hx]
    have hs (a) (ha : draw V x a ≠ 0) : AbsCont (draw V x) (row V a) :=
      row_support V (by rw [joint_draw]; exact mul_ne_zero hx ha)
    have he (a) : draw V x a * (∑ c, δ (draw V x c) (row V a c)) =
        log 2 * (draw V x a * KL (draw V x) (row V a)) := by
      by_cases ha : draw V x a = 0
      · simp [ha]
      rw [sum_distance (draw_pmf V x) (row_pmf V a) (hs a ha),mul_left_comm]
    have ht := signed_average (row V) (draw_pmf V x) (row_pmf V) hs
    simp only [he,← mul_sum] at ht
    simp only [joint_draw,mul_assoc,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left ht (V.base_isPMF.nonneg x)]
  have ht := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_comm,← mul_sum,sum_comm (f := fun x a => V.joint (a,x)*KL _ _),
    signed_eq,← defect_kl] at ht
  linarith only [ht]

end
end Solution.Coupling
