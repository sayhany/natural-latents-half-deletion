import Solution.Arms.RationalLoss
import Solution.Arms.DiscountTerms

/-!
# Cost per position at two endpoints

Majorize the loss by a cubic. The first four terms of the logarithm
then pay for the debit with an affine coefficient.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

private lemma poly_start {u : ℝ} (hu : 0 ≤ u) (ht : u ≤ 0.384) :
    let w := 0.455*u / (a-0)
    (a-0)*(w^2/16+0.074*w^3)+0.133532*(0.455*u) ≤
      (0.06076+0.00875*u)*(u+u^2/2+u^3/3+u^4/4) := by
  unfold a
  dsimp only
  norm_num
  have h₁ := mul_nonneg (sq_nonneg u) (sq_nonneg (u-0.384))
  have h₂ := mul_le_mul_of_nonneg_left ht (sq_nonneg u)
  linarith only [hu,h₁,h₂,pow_nonneg hu 5,sq_nonneg u]

private lemma poly_stop {u : ℝ} (hu : 0 ≤ u) (ht : u ≤ 0.384) :
    let w := 0.455*u / (a-0.095)
    (a-0.095)*(w^2/16+0.091*w^3)+0.133532*(0.455*u) ≤
      (0.06076+0.035*u)*(u+u^2/2+u^3/3+u^4/4) := by
  unfold a
  dsimp only
  norm_num
  have h₁ := mul_nonneg (sq_nonneg u) (sq_nonneg (u-0.384))
  have h₂ := mul_le_mul_of_nonneg_left ht (sq_nonneg u)
  linarith only [hu,h₁,h₂,pow_nonneg hu 5,sq_nonneg u]

lemma start_debit {u : ℝ} (hu : 0 ≤ u) (ht : u ≤ 0.384) :
    debit u 0 + tariff*(0.455*u) ≤ (0.06076 + 0.00875*u)*(-log (1-u)) := by
  have hw : 0.455*u/(a-0) ≤ 0.449 := by rw [div_le_iff₀ (by norm_num [a])]; unfold a; linarith only [ht]
  have h := cubic_loss (by unfold a; norm_num; positivity) hw (by norm_num)
    (by norm_num : (0:ℝ) ≤ 0.074) (by norm_num)
  exact (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num [a]))
    (mul_le_mul_of_nonneg_right tariff_bounds.2 (by positivity))).trans
    ((poly_start hu ht).trans (mul_le_mul_of_nonneg_left
      (log_quartic hu (by linarith only [ht])) (by positivity)))

lemma stop_debit {u : ℝ} (hu : 0 ≤ u) (ht : u ≤ 0.384) :
    debit u 0.095 + tariff*(0.455*u) ≤ (0.06076 + 0.035*u)*(-log (1-u)) := by
  have hw : 0.455*u/(a-0.095) ≤ 0.594 := by rw [div_le_iff₀ (by norm_num [a])]; unfold a; linarith only [ht]
  have h := cubic_loss (by unfold a; norm_num; positivity) hw (by norm_num)
    (by norm_num : (0:ℝ) ≤ 0.091) (by norm_num)
  exact (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num [a]))
    (mul_le_mul_of_nonneg_right tariff_bounds.2 (by positivity))).trans
    ((poly_stop hu ht).trans (mul_le_mul_of_nonneg_left
      (log_quartic hu (by linarith only [ht])) (by positivity)))

end
end Solution.Arms
