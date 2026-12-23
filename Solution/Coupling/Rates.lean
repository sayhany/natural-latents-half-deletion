import Solution.Coupling.Threshold

/-!
# Explicit prices for the capped transitions

For information coefficients of 1, 2, 3 and 7.6, the
indicated thresholds reduce the cost. At other weights use the
threshold 1 + 4/k.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Real
open Rounding (δ)
noncomputable section

def fee (a : ℝ) : ℝ :=
  if a = 1 then 8.20375 else if a = 2 then 8.73643 else if a = 3 then 9.53424
  else if a = 7.6 then 10.4019 else 10.81865

lemma fee_nn (a : ℝ) : 0 ≤ fee a := by unfold fee; split_ifs <;> norm_num

lemma paid_power {h : ℝ} (hh : 0 < h) (n : ℕ) (hn : h^n ≤ 2^4) :
    (n:ℝ)*log h ≤ 4*log 2 := by
  have ht := log_le_log (pow_pos hh n) hn
  rw [log_pow,log_pow] at ht
  norm_num at ht
  exact ht

lemma rate_of_bounds {a : ℝ} (h A B c l : ℝ) (hh : 1 ≤ h)
    (hc : 0 < c) (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ l)
    (hp : a * log h ≤ 4 * log 2)
    (hs : 4 ≤ A*(1-c)+B) (ht : B-A*log c ≤ l)
    (hu : l * 0.69315 ≤ a*(h-1)) (hf : (A+1.951*B+7.804)*0.693147181 ≤ fee a) :
    ∃ P : Rates (a/log 2), (P.A+1.951*P.B+7.804)*log 2 ≤ fee a := by
  have h₂ := log_pos one_lt_two
  have h₁ : a/log 2 * log h ≤ 4 := by rwa [div_mul_eq_mul_div,div_le_iff₀ h₂]
  have h₃ : B-A*log c ≤ a/log 2*(h-1) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
    exact (mul_le_mul ht (show log 2 ≤ 0.69315 by linarith only [log_two_lt_d9]) h₂.le hl).trans hu
  exact ⟨⟨h,A,B,c,hh,h₁,hc,ha,hb,hs,h₃⟩,
    (mul_le_mul_of_nonneg_left (show log 2 ≤ 0.693147181 by linarith only [log_two_lt_d9])
      (by positivity : 0 ≤ A+1.951*B+7.804)).trans hf⟩

theorem rates (a : ℝ) (ha : 0 < a) :
    ∃ P : Rates (a/log 2), (P.A+1.951*P.B+7.804)*log 2 ≤ fee a := by
  by_cases h₁ : a = 1
  · subst a
    refine rate_of_bounds 16 (512/127) 0 (1/128) 20 (by norm_num) (by norm_num) (by norm_num)
      le_rfl (by norm_num) ?_ (by norm_num) ?_ (by norm_num) (by norm_num [fee])
    · simpa using paid_power (show (0:ℝ) < 16 by norm_num) 1 (by norm_num)
    rw [one_div,log_inv,show (128:ℝ) = 2^7 by norm_num,log_pow]
    push_cast
    linarith only [log_two_lt_d9]
  by_cases h₂ : a = 2
  · subst a
    refine rate_of_bounds 4 4.8 0 (1/6) 8.651 (by norm_num) (by norm_num) (by norm_num)
      le_rfl (by norm_num) ?_ (by norm_num) ?_ (by norm_num) (by norm_num [fee])
    · exact_mod_cast paid_power (show (0:ℝ) < 4 by norm_num) 2 (by norm_num)
    have h := log_le_log (by norm_num : (0:ℝ) < 6^5) (by norm_num : (6:ℝ)^5 ≤ 2^13)
    rw [log_pow,log_pow] at h
    rw [one_div,log_inv]
    push_cast at h
    linarith only [h,log_two_lt_d9]
  have h₄ : log (1/4) = -(2 * log 2) := by
    rw [one_div,log_inv,show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  by_cases h₃ : a = 3
  · subst a
    refine rate_of_bounds 2.518 4 1 (1/4) 6.546 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) (by norm_num [fee])
    · exact_mod_cast paid_power (show (0:ℝ) < 2.518 by norm_num) 3 (by norm_num)
    rw [h₄]
    linarith only [log_two_lt_d9]
  by_cases h₇ : a = 7.6
  · subst a
    refine rate_of_bounds 1.4402 1.298 3.0265 (1/4) 4.826 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) ?_ (by norm_num) (by norm_num [fee])
    · have ht := log_le_log (by norm_num : (0:ℝ) < 1.4402^19)
        (by norm_num : (1.4402:ℝ)^19 ≤ 2^10)
      rw [log_pow,log_pow] at ht
      push_cast at ht
      linarith only [ht]
    rw [h₄]
    linarith only [log_two_lt_d9]
  let k := a/log 2
  have hk : 0 < k := div_pos ha (log_pos one_lt_two)
  have he : 1 ≤ 1 + 4/k := le_add_of_nonneg_right (by positivity)
  have hp : k*((1+4/k)-1) = 4 := by rw [add_sub_cancel_left,mul_div_cancel₀ _ hk.ne']
  refine ⟨⟨1+4/k,0,4,1,he,?_,zero_lt_one,le_rfl,by norm_num,by norm_num,?_⟩,?_⟩
  · exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (zero_lt_one.trans_le he)) hk.le).trans_eq hp
  · simp only [zero_mul,sub_zero]
    exact hp.ge
  change (0+1.951*4+7.804)*log 2 ≤ fee a
  simp only [fee,if_neg h₁,if_neg h₂,if_neg h₃,if_neg h₇]
  linarith only [log_two_lt_d9]

end
end Solution.Coupling
