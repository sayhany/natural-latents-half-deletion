import Solution.Arms.Mass
import Solution.Arms.Tangent

/-!
# Every survivor obeys one binary entropy bound

The excess of the sum of the two silence probabilities over its
balanced value is offset by the entropy deficit of the posterior.
Pinsker's inequality suffices for the chosen mixing probability.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

lemma energy {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u-v)^2 ≤ 2*(u+v)*log 2*(u+v-mix u v) := by
  have h := row_trade hu.le hv.le (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) ((u-v)/(2*(u+v)))
  have he : lg (1/2) = -1 := by
    rw [lg_eq_log_div,one_div,log_inv,neg_div,div_self (log_pos one_lt_two).ne']
  rw [he] at h
  field_simp at h
  linarith only [h]

lemma balanced_view {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (he : x*y ≤ base) :
    1/2 * mix (blank x) (blank y) ≤ 0.4358 := by
  let u := blank x
  let v := blank y
  have hp : 0 < u+v := add_pos (blank_pos hx) (blank_pos hy)
  have hs : x+y ≤ 1.1444 := by
    unfold base at he
    linarith only [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy'),he]
  have h₁ : 2*(u+v)*log 2 ≤ retain*(x+y+0.76) := by
    apply (mul_le_mul_of_nonneg_left log_two_lt_d9.le (mul_pos zero_lt_two hp).le).trans
    unfold u v blank retain
    linarith only [hs]
  have h₂ : 2*(u+v)*log 2*(u+v-0.8716) ≤ (u-v)^2 := by
    rcases le_total (u+v) 0.8716 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (mul_pos (mul_pos zero_lt_two hp) (log_pos one_lt_two)).le
        (sub_nonpos.mpr h)).trans (sq_nonneg _)
    apply (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h)).trans
    unfold u v blank retain
    unfold base at he
    linarith only [he]
  have ht := h₂.trans (energy (blank_pos hx) (blank_pos hy))
  have h₃ := le_of_mul_le_mul_left ht (mul_pos (mul_pos zero_lt_two hp) (log_pos one_lt_two))
  change u+v-0.8716 ≤ u+v-mix u v at h₃
  change 1/2 * mix u v ≤ _
  linarith only [h₃]

end
end Solution.Arms
