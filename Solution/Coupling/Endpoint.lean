import Solution.Coupling.Directed

/-!
# An endpoint comparison for relative entropy

For 0 < y ≤ x ≤ z, if k times the forward divergence from z to y
is covered by A times the reverse divergence plus B times the
difference, the same is true at x. The ratio of the two divergences
is bounded by the square root of the likelihood ratio.
-/

namespace Solution.Coupling
open Finset Real
open Rounding (δ)
noncomputable section

lemma ratio_bound {x y : ℝ} (hy : 0 < y) (hx : y ≤ x) :
    ∃ w : ℝ, 1 ≤ w ∧ w^2*y = x ∧ δ x y ≤ w * δ y x := by
  let w := √(x/y)
  have hw : 1 ≤ w := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [show w^2 = x/y from sq_sqrt (div_nonneg (hy.le.trans hx) hy.le),one_pow]
    exact (one_le_div hy).mpr hx
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have he : w^2*y = x := by
    rw [show w^2 = x/y from sq_sqrt (div_nonneg (hy.le.trans hx) hy.le),div_mul_cancel₀ _ hy.ne']
  refine ⟨w,hw,he,?_⟩
  have h := self_le_sinh_iff.mpr (log_nonneg hw)
  rw [Real.sinh_eq,exp_neg,exp_log hw'] at h
  have ht : 2*w*log w ≤ w^2-1 := by field_simp at h; linarith only [h]
  rw [← he]
  unfold Rounding.δ
  rw [log_mul (pow_ne_zero _ hw'.ne') hy.ne',log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (w+1)*y by positivity)]

lemma forward_ge {x y : ℝ} (hy : 0 < y) (hx : y ≤ x) : δ y x ≤ δ x y := by
  unfold Rounding.δ
  linarith only [log_mean hy hx]

lemma divergence_endpoint {x y z k A B : ℝ} (hy : 0 < y) (hx : y ≤ x) (hz : x ≤ z)
    (hk : 0 ≤ k) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : k * δ z y ≤ A * δ y z + B*(z-y)) :
    k * δ x y ≤ A * δ y x + B*(x-y) := by
  obtain ⟨w,hw,hw',hh⟩ := ratio_bound hy hx
  have hx' := hy.trans_le hx
  have hz' := hx'.trans_le hz
  have hδ := Rounding.δ_nonneg hy.le hx'.le (by simp [hx'.ne'])
  have h₀ := mul_le_mul_of_nonneg_left hh hk
  rcases le_total (k*w) A with h|h
  · linarith only [h₀,mul_le_mul_of_nonneg_right h hδ,mul_nonneg hb (sub_nonneg.mpr hx)]
  have ht : A*y*w ≤ k*x := by
    rw [← hw']
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ w*y)]
  have hu : A*y ≤ k*x :=
    (le_mul_of_one_le_right (mul_nonneg ha hy.le) hw).trans ht
  have h₁ : A*y * δ x y ≤ k*x * δ y x := by
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg ha hy.le),
      mul_le_mul_of_nonneg_right ht hδ]
  have h₂ : A*y * δ x z ≤ k*x * δ z x :=
    mul_le_mul hu (forward_ge hx' hz)
      (Rounding.δ_nonneg hx'.le hz'.le (by simp [hz'.ne'])) (mul_nonneg hk hx'.le)
  let m := k*x*(log x-log y) - A*(x-y) - B*x
  have hl : x*(k * δ x y - A * δ y x - B*(x-y)) ≤ (x-y)*m := by
    unfold m; unfold Rounding.δ at *
    linarith only [h₁]
  rcases le_total m 0 with hm|hm
  · apply le_of_mul_le_mul_left _ hx'
    linarith only [hl,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) hm]
  have hr : x*(k * δ x y - A * δ y x - B*(x-y)) + (z-x)*m ≤
      x*(k * δ z y - A * δ y z - B*(z-y)) := by
    unfold m; unfold Rounding.δ at *
    linarith only [h₂]
  apply le_of_mul_le_mul_left _ hx'
  linarith only [hr,mul_nonneg (sub_nonneg.mpr hz) hm,mul_le_mul_of_nonneg_left he hx'.le]

end
end Solution.Coupling
