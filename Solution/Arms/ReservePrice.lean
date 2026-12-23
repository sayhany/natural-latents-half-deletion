import Solution.Arms.DebitBounds

/-!
# Uniform lower bounds for the reserve

For m ≥ 4 sum the logarithmic bounds over the m positions.
When m = 3 the exact count and the upper bound on 1-t suffice.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

lemma reserve_many {m : ℕ} {u x : ℝ} (hu : 0 ≤ u) (ht : u ≤ 0.384)
    (he : (1-u)^m = base) (hx : 0 ≤ x) (hy : x ≤ 0.095) :
    0.0681 - 0.015*u - 0.73*x ≤ reserve m u x := by
  have hi {z r : ℝ} (hr : 0 ≤ r) (h : debit u z + tariff*(0.455*u) ≤
      (0.06076 + r*u)*(-log (1-u))) :
      m*(debit u z+tariff*(0.455*u)) ≤ (0.06076 + r*u)*1.93518 := by
    apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)).trans
    rw [mul_left_comm,mul_neg,← log_pow,he]
    exact mul_le_mul_of_nonneg_left (by linarith only [log_base.1]) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left log_two_gt_d9.le hu
  have h₂ := mul_le_mul_of_nonneg_left log_two_lt_d9.le hu
  apply reserve_line hu hx hy (by norm_num) (by unfold a; linarith only [ht])
  · rw [reserve,le_div_iff₀ (log_pos one_lt_two),toll]
    unfold a
    linarith only [hi (by norm_num) (start_debit hu ht),tariff_bounds.1,h₁,h₂,ht,log_two_gt_d9,log_two_lt_d9]
  rw [reserve,le_div_iff₀ (log_pos one_lt_two),toll]
  unfold a
  linarith only [hi (by norm_num) (stop_debit hu ht),tariff_bounds.1,h₁,h₂,ht,log_two_gt_d9,log_two_lt_d9]

lemma reserve_three {u x : ℝ} (hu : 0 ≤ u) (ht : u ≤ 0.4754)
    (hx : 0 ≤ x) (hy : x ≤ 0.073) :
    0.0595 - 0.817*x ≤ reserve 3 u x := by
  have hh := mul_le_mul_of_nonneg_left ht tariff_pos.le
  apply reserve_line hu hx hy (by norm_num) (by unfold a; linarith only [ht])
  · have h : 0.455*u/(a-0) ≤ 0.55564 := by
      rw [div_le_iff₀ (by norm_num [a])]
      unfold a
      linarith only [ht]
    have he := (loss_inc (by unfold a; norm_num; positivity) h (by norm_num)).trans loss_first
    rw [reserve,le_div_iff₀ (log_pos one_lt_two),toll,debit]
    unfold a at he ⊢
    push_cast
    linarith only [he,tariff_bounds.1,tariff_bounds.2,hh,log_two_gt_d9,log_two_lt_d9]
  have h : 0.455*u/(a-0.073) ≤ 0.68388 := by
    rw [div_le_iff₀ (by norm_num [a])]
    unfold a
    linarith only [ht]
  have he := (loss_inc (by unfold a; norm_num; positivity) h (by norm_num)).trans loss_last
  rw [reserve,le_div_iff₀ (log_pos one_lt_two),toll,debit]
  unfold a at he ⊢
  push_cast
  linarith only [he,tariff_bounds.1,tariff_bounds.2,hh,log_two_gt_d9,log_two_lt_d9]

end
end Solution.Arms
