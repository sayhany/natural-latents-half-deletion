import Solution.Coupling.Rational

/-!
# A quadratic correction to the deviation estimate

Use two different probability weights, one for the quadratic
deviations and one for their squares. The latter can be summed by
taking the same tangent to each square.
-/

namespace Solution.Coupling.Ordered
open stoch_to_det Finset Real
open Rounding (δ)
noncomputable section

def center (x y : ℝ) := (x+2*y)/3
def second (x y : ℝ) := (7*x+8*y)/15
def dev (x y : ℝ) := (x-y)/center x y
def energy (x y : ℝ) := center x y * dev x y ^ 2

lemma center_nn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ center x y := by
  unfold center
  positivity

lemma energy_nn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ energy x y :=
  mul_nonneg (center_nn hx hy) (sq_nonneg _)

lemma center_dev {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : center x y * dev x y = x-y := by
  by_cases h : center x y = 0
  · unfold center at h
    rw [show x = y by linarith]
    simp [dev]
  exact mul_div_cancel₀ _ h

lemma energy_formula (x y : ℝ) : energy x y = 3*(x-y)^2/(x+2*y) := by
  by_cases h : x+2*y = 0
  · simp [energy,center,h]
  unfold energy dev center
  field_simp

set_option maxHeartbeats 800000 in
lemma sharp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    energy x y + (energy x y)^2 / (18 * second x y) ≤ 2 * δ x y := by
  rcases hx.eq_or_lt with e|e
  · rw [← e,energy_formula,second,Rounding.δ]
    field_simp
    linarith only [pow_pos hy 4]
  have h := mul_nonneg hy.le (surplus_nn (div_pos e hy))
  unfold surplus at h
  rw [log_div e.ne' hy.ne'] at h
  rw [energy_formula,second,Rounding.δ]
  field_simp at h ⊢
  linarith only [h]

lemma energy_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y = 0 → x = 0) (t : ℝ) :
    energy x y + (2*t*energy x y-t^2*second x y)/18 ≤ 2*δ x y := by
  rcases hy.eq_or_lt with h|h
  · simp [hs h.symm,← h,energy,center,second,Rounding.δ]
  apply le_trans _ (sharp hx h)
  apply add_le_add_right
  have hp : 0 < second x y := by unfold second; positivity
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [sq_nonneg (energy x y - t*second x y)]

variable {α : Type} [Fintype α] {q r : α → ℝ}

def total (q r : α → ℝ) := ∑ i, energy (q i) (r i)

lemma center_sum (hq : IsPMF q) (hr : IsPMF r) : ∑ i, center (q i) (r i) = 1 := by
  simp only [center,← sum_div,sum_add_distrib,← mul_sum,Rounding.one hq,Rounding.one hr]
  norm_num

lemma total_le (hq : IsPMF q) (hr : IsPMF r) (hs : AbsCont q r) :
    total q r + total q r ^ 2 / 18 ≤ 2 * ∑ i, δ (q i) (r i) := by
  have he : ∑ i, second (q i) (r i) = 1 := by
    simp only [second,← sum_div,sum_add_distrib,← mul_sum,Rounding.one hq,Rounding.one hr]
    norm_num
  have h := sum_le_sum (s := univ) fun i _ =>
    energy_tangent (hq.nonneg i) (hr.nonneg i) (hs i) (total q r)
  rw [sum_add_distrib,← sum_div,sum_sub_distrib,← mul_sum,← mul_sum,he,← mul_sum] at h
  unfold total at *
  linarith only [h]

end
end Solution.Coupling.Ordered
