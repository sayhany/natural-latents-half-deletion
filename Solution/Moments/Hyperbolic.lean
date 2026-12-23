import Solution.Moments.Odds

/-!
# A polynomial lower test for the exchange odds

Write x and y for the scaled jumps on the two blocks and u for the
scaled midpoint of the two full spin sums. The squared odds are at
least x² y² / 4 times exp(-(x² + y²)/4 - 2u²). A tangent to the
exponential will leave just moments of degree at most six.
-/

namespace Solution.Signals
open stoch_to_det Finset Real
noncomputable section

lemma sinh_base (x : ℝ) : x ^ 2 ≤ sinh x ^ 2 := by
  rw [sq_le_sq, abs_sinh]
  exact self_le_sinh_iff.mpr (abs_nonneg x)

lemma sinh_double (x : ℝ) :
    sinh x ^ 2 = 4 * sinh (x/2) ^ 2 + 4 * (sinh (x/2) ^ 2) ^ 2 := by
  have h := Real.sinh_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  rw [h, mul_pow, mul_pow, cosh_sq]
  ring

lemma sinh_quartic (x : ℝ) : x ^ 2 + 5/16 * (x ^ 2) ^ 2 ≤ sinh x ^ 2 := by
  have h (t : ℝ) : t ^ 2 + (t ^ 2) ^ 2 / 4 ≤ sinh t ^ 2 := by
    linarith only [sinh_double t, sinh_base (t/2),
      pow_le_pow_left₀ (sq_nonneg _) (sinh_base (t/2)) 2]
  linarith only [sinh_double x, h (x/2),
    pow_le_pow_left₀ (sq_nonneg _) (sinh_base (x/2)) 2]

lemma hyperbolic_factor (x : ℝ) :
    x ^ 2 * (1 + cosh x ^ 2) ≤ 2 * exp (x ^ 2 / 4) * sinh x ^ 2 := by
  let z := x ^ 2
  have h₀ : 0 ≤ z := sq_nonneg x
  have h₁ : 0 ≤ 2 - z / 2 + z ^ 2 / 16 := by linarith [sq_nonneg (z - 4)]
  have h₂ : 2 * z ≤ (2 - z / 2 + z ^ 2 / 16) * (z + 5/16 * z ^ 2) := by
    have hp : 0 ≤ 5 * z ^ 2 - 24 * z + 32 := by linarith only [sq_nonneg (5*z-12)]
    linarith only [mul_nonneg (sq_nonneg z) hp]
  have h₃ := mul_le_mul_of_nonneg_left (sinh_quartic x) h₁
  have h₄ := mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg (show 0 ≤ z/4 by positivity))
    (sq_nonneg (sinh x))
  unfold z at *
  rw [cosh_sq]
  linarith only [h₂,h₃,h₄]

lemma cosh_sum_bound (x y u : ℝ) :
    (cosh (2*u) + cosh x * cosh y) ^ 2 ≤
      exp (2*u^2) * ((1 + cosh x ^ 2) * (1 + cosh y ^ 2)) := by
  have hc : 1 ≤ cosh x * cosh y := one_le_mul_of_one_le_of_one_le (one_le_cosh _) (one_le_cosh _)
  have hs : cosh (2*u) + cosh x * cosh y ≤ cosh u ^ 2 * (1 + cosh x * cosh y) := by
    rw [cosh_two_mul, Real.sinh_sq]
    linarith only [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (one_le_cosh u) (n := 2)))
      (sub_nonneg.mpr hc)]
  have he : (cosh u ^ 2) ^ 2 ≤ exp (2*u^2) := by
    rw [show 2*u^2 = ↑(4:ℕ) * (u ^ 2 / 2) by norm_num; ring, exp_nat_mul, ← pow_mul]
    exact pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _
  have ht : (1 + cosh x * cosh y) ^ 2 ≤ (1 + cosh x ^ 2) * (1 + cosh y ^ 2) := by
    linarith only [sq_nonneg (cosh x - cosh y)]
  apply (pow_le_pow_left₀ (by linarith [one_le_cosh (2*u)]) hs 2).trans
  rw [mul_pow]
  exact mul_le_mul he ht (sq_nonneg _) (exp_pos _).le

def exponent (x y u : ℝ) := (x^2 + y^2)/4 + 2*u^2

lemma hyperbolic_test (x y u : ℝ) :
    x ^ 2 * y ^ 2 / 4 * exp (-(exponent x y u)) ≤
      (sinh x * sinh y / (cosh (2*u) + cosh x * cosh y)) ^ 2 := by
  have hd : 0 < cosh (2*u) + cosh x * cosh y := add_pos (cosh_pos _)
    (mul_pos (cosh_pos _) (cosh_pos _))
  rw [exp_neg, ← div_eq_mul_inv, div_pow, mul_pow, div_le_div_iff₀ (exp_pos _) (by positivity)]
  have ha := mul_le_mul_of_nonneg_left (cosh_sum_bound x y u)
    (show 0 ≤ x ^ 2 * y ^ 2 / 4 by positivity)
  have ht := mul_le_mul (hyperbolic_factor x) (hyperbolic_factor y) (by positivity) (by positivity)
  rw [show exponent x y u = x ^ 2/4 + y ^ 2/4 + 2*u^2 by unfold exponent; ring, exp_add, exp_add]
  linarith only [ha, mul_le_mul_of_nonneg_right ht (exp_pos (2*u^2)).le]

lemma exp_tangent (z : ℝ) : 4/9 * (9/5 - z) ≤ exp (-z) := by
  have h₁ : 4/9 ≤ exp (-(4/5)) := by
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
    have h₂ : exp (4/5) ≤ 9/4 := by
      apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by norm_num)
      rw [← exp_nat_mul, show (↑(5:ℕ):ℝ) * (4/5) = ↑(4:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 4).trans (by norm_num)
    linarith
  rcases le_total (9/5 - z) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h).trans (exp_pos _).le
  have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (4/5-z)) (exp_pos (-(4/5))).le
  rw [← exp_add, show -(4/5) + (4/5-z) = -z by ring] at h₂
  linarith only [h₂, mul_le_mul_of_nonneg_right h₁ h]

lemma cosh_add_pair (a b c d : ℝ) :
    cosh (a+b) * cosh (c+d) + cosh (c+b) * cosh (a+d) =
      cosh ((a+b)+(c+d)) + cosh (a-c) * cosh (b-d) := by
  simp only [Real.cosh_add, Real.cosh_sub, Real.sinh_add]
  ring

variable {n : ℕ}

def mid (S : Finset (Fin n)) (z : Samples n) := (block S z.1 + block S z.2) / 2

lemma contrast_eq (S : Finset (Fin n)) (s : ℝ) (z : Samples n) :
    contrast S s z = sinh (s * jump S z) * sinh (s * jump Sᶜ z) /
      (cosh (2 * (s * mid univ z)) + cosh (s * jump S z) * cosh (s * jump Sᶜ z)) := by
  have hh : pair (signal n s) z + pair (signal n s) (exchange S z) =
      base n s ^ 2 * (cosh (2 * (s * mid univ z)) +
        cosh (s * jump S z) * cosh (s * jump Sᶜ z)) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := block_exchange S z
    have h (x : Cube n) :
        signal n s x = base n s * cosh (s * block S x + s * block Sᶜ x) := by
      rw [signal_cosh, ← block_sum S x, mul_add]
    have hmid : 2 * (s * mid univ z) = (s * block S z.1 + s * block Sᶜ z.1) +
        (s * block S z.2 + s * block Sᶜ z.2) := by
      rw [mid, ← mul_add s, ← mul_add s, block_sum, block_sum]
      unfold block
      ring
    simp only [pair, h, h₁, h₂, h₃, h₄, hmid, jump, mul_sub]
    rw [← cosh_add_pair]
    ring
  rw [contrast, odds, density_det, hh, mul_div_mul_left _ _ (pow_ne_zero _ (base_pos n s).ne')]

def weight (S : Finset (Fin n)) (z : Samples n) := jump S z ^ 2 * jump Sᶜ z ^ 2

def decay (S : Finset (Fin n)) (z : Samples n) :=
  (jump S z ^ 2 + jump Sᶜ z ^ 2)/4 + 2 * mid univ z ^ 2

lemma odds_test (S : Finset (Fin n)) (s : ℝ) (z : Samples n) :
    s ^ 4 / 9 * (9/5 * weight S z - s ^ 2 * (weight S z * decay S z)) ≤
      contrast S s z ^ 2 := by
  rw [contrast_eq]
  apply le_trans _ (hyperbolic_test _ _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_tangent _) (by positivity))
  unfold weight decay exponent
  exact le_of_eq (by ring)

end
end Solution.Signals
