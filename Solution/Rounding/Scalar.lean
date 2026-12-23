import stoch_to_det.NVarCoordinates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Scalar estimates for finite distributions

All calculations in the rounding argument use natural logarithms.
The linear correction in δ makes it nonnegative even for unnormalized
masses. The squared difference of square roots controls the same
quantity when the likelihood ratio is bounded.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

def δ (a b : ℝ) := a * (log a - log b) - a + b

def hsq (a b : ℝ) := (√a - √b) ^ 2

variable {a b c : ℝ}

lemma scalar_var (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) (t : ℝ) :
    a * t ≤ δ a b + b * (exp t - 1) := by
  unfold δ
  by_cases hz : a = 0
  · rw [hz]
    linarith only [mul_nonneg hb (exp_pos t).le]
  have hb' := mt hab hz
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (t + log b - log a)) ha
  rw [exp_sub, exp_add, exp_log (hb.lt_of_ne (Ne.symm hb')), exp_log (ha.lt_of_ne (Ne.symm hz)),
    mul_div_cancel₀ _ hz] at h
  linarith

lemma hsq_le_δ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    hsq a b ≤ δ a b := by
  by_cases hz : a = 0
  · simp [hz, δ, hsq, sq_sqrt hb]
  have ha' := ha.lt_of_ne (Ne.symm hz)
  have hb' := hb.lt_of_ne (Ne.symm (mt hab hz))
  have h := scalar_var ha hb hab (log (√a) - log (√b))
  rw [exp_sub, exp_log (sqrt_pos.mpr ha'), exp_log (sqrt_pos.mpr hb'),
    log_sqrt ha, log_sqrt hb, mul_sub b, ← mul_div_assoc b] at h
  have he : b * √a / √b = √a * √b := by
    rw [div_eq_iff (sqrt_pos.mpr hb').ne']
    linear_combination -√a * sq_sqrt hb
  rw [he] at h
  unfold δ at h ⊢
  unfold hsq
  linarith only [h, sq_sqrt ha, sq_sqrt hb]

lemma δ_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    0 ≤ δ a b :=
  (sq_nonneg _).trans (hsq_le_δ ha hb hab)

/-- The geometric mean is the optimizer when paying for two divergences
from the same input. This saves a factor of two over a triangle bound. -/
lemma hsq_joint (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : b = 0 → a = 0) (hac : c = 0 → a = 0) :
    hsq b c ≤ δ a b + δ a c := by
  by_cases hz : a = 0
  · simp only [hz, δ, zero_mul]
    unfold hsq
    linarith only [sq_sqrt hb, sq_sqrt hc, mul_nonneg (sqrt_nonneg b) (sqrt_nonneg c)]
  have hb' := sqrt_pos.mpr (hb.lt_of_ne (Ne.symm (mt hab hz)))
  have hc' := sqrt_pos.mpr (hc.lt_of_ne (Ne.symm (mt hac hz)))
  have h := δ_nonneg ha (mul_pos hb' hc').le (fun h => ((mul_pos hb' hc').ne' h).elim)
  unfold δ at *
  rw [log_mul hb'.ne' hc'.ne', log_sqrt hb, log_sqrt hc] at h
  unfold hsq
  linarith only [h, sq_sqrt hb, sq_sqrt hc]

lemma hsq_tri (a b c : ℝ) : hsq a c ≤ 2 * (hsq a b + hsq b c) := by
  unfold hsq
  linarith only [sq_nonneg (√a - 2 * √b + √c)]

lemma hsq_symm (a b : ℝ) : hsq a b = hsq b a := by
  unfold hsq
  ring

lemma mass_of_high (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 4 * b ≤ a) : a ≤ 4 * hsq a b := by
  have h₁ : 2 * √b ≤ √a := by
    nlinarith only [sq_sqrt ha, sq_sqrt hb, h, sqrt_nonneg a, sqrt_nonneg b]
  unfold hsq
  nlinarith only [sq_sqrt ha, h₁, sqrt_nonneg a]

lemma ratio_sq (ha : 0 ≤ a) (hb : 0 < b) (h : a ≤ 4 * b) :
    (a - b) ^ 2 / b ≤ 9 * hsq a b := by
  have hu : √a ≤ 2 * √b := by
    nlinarith only [sq_sqrt ha, sq_sqrt hb.le, h, sqrt_nonneg a, sqrt_nonneg b]
  have hu' : (√a + √b) ^ 2 ≤ 9 * b := by
    nlinarith only [sq_sqrt hb.le, hu, sqrt_nonneg a, sqrt_nonneg b]
  rw [div_le_iff₀ hb, show a - b = (√a - √b) * (√a + √b) by
    linarith only [sq_sqrt ha, sq_sqrt hb.le], mul_pow]
  unfold hsq
  linarith only [mul_le_mul_of_nonneg_left hu' (sq_nonneg (√a - √b))]

lemma δ_transfer (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : b = 0 → a = 0) (hbc : b ≤ 4 * c) :
    δ a c ≤ 2 * δ a b + 9 * hsq b c := by
  by_cases hz : c = 0
  · have hb₀ : b = 0 := by linarith
    simp [hz, hb₀, hab hb₀, δ, hsq]
  have hc' := hc.lt_of_ne (Ne.symm hz)
  have hh := ratio_sq hb hc' hbc
  by_cases hb₀ : b = 0
  · simp [hab hb₀, hb₀, δ, hsq, sq_sqrt hc]
    linarith
  have ht := scalar_var ha hb hab (log b - log c)
  rw [exp_sub, exp_log (hb.lt_of_ne (Ne.symm hb₀)), exp_log hc'] at ht
  have he : b * (b / c - 1) - b + c = (b - c) ^ 2 / c := by field_simp; ring
  unfold δ at *
  linarith only [ht, he, hh]

lemma log_square {z k : ℝ} (hz : 0 < z) (hk : 2 ≤ k) (hu : z ≤ k) :
    2 * z ^ 2 * log z - z ^ 2 + 1 ≤ (k+1) * (z - 1)^2 := by
  rcases le_total z 1 with h|h
  · linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hz) (sq_nonneg z),
      mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (z-1)),
      mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (z-1))]
  · have he := self_le_sinh_iff.mpr (log_nonneg h)
    rw [Real.sinh_eq, exp_neg, exp_log hz] at he
    have ht := mul_le_mul_of_nonneg_left he (sq_nonneg z)
    rw [show z ^ 2 * ((z - z⁻¹) / 2) = (z ^ 3 - z) / 2 by field_simp] at ht
    linarith only [ht, mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (z-1))]

lemma δ_le_hsq_bounded {k : ℝ} (hk : 2 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ k^2 * b) :
    δ a b ≤ (k + 1) * hsq a b := by
  by_cases hz : a = 0
  · simp [hz, δ, hsq, sq_sqrt hb]; nlinarith
  have ha' := ha.lt_of_ne (Ne.symm hz)
  have hb' : 0 < b := hb.lt_of_ne (fun he => by rw [← he, mul_zero] at h; linarith)
  have hh : √a ≤ k * √b := by
    have ht : (k * √b) ^ 2 = k^2 * b := by rw [mul_pow, sq_sqrt hb]
    have hk' : 0 ≤ k := by linarith
    nlinarith only [sq_sqrt ha, ht, h, sqrt_nonneg a, mul_nonneg hk' (sqrt_nonneg b)]
  have he := log_square (div_pos (sqrt_pos.mpr ha') (sqrt_pos.mpr hb')) hk
    ((div_le_iff₀ (sqrt_pos.mpr hb')).mpr hh)
  rw [log_div (sqrt_pos.mpr ha').ne' (sqrt_pos.mpr hb').ne', log_sqrt ha, log_sqrt hb,
    div_pow, sq_sqrt ha, sq_sqrt hb, div_sub_one (sqrt_pos.mpr hb').ne',
    div_pow, sq_sqrt hb] at he
  field_simp at he
  unfold δ hsq
  linarith only [he]

lemma δ_le_hsq (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ 4 * b) :
    δ a b ≤ 3 * hsq a b := by
  convert δ_le_hsq_bounded le_rfl ha hb (by linarith : a ≤ 2^2 * b) using 2 <;> norm_num

lemma reference_mass (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    b ≤ 8 / 5 * (δ a b + a) := by
  have ht := scalar_var ha hb hab (-1)
  rw [exp_neg] at ht
  have he : (exp 1)⁻¹ ≤ 3 / 8 := by
    rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  linarith only [ht, mul_le_mul_of_nonneg_left he hb]

end
end Solution.Rounding
