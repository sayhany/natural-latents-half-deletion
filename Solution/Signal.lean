import Solution.Products
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# A shared sign observed through weak binary channels

The two product components have opposite log-likelihoods relative to the same
constant. Their mixture has density proportional to cosh of the signed sum.
-/

namespace Solution.Signals
open stoch_to_det Finset Real
noncomputable section

def spin (b : Bit) : ℝ := if b = 0 then 1 else -1

def coin (s : ℝ) (b : Bit) := exp (s * spin b) / (2 * cosh s)

lemma coin_pos (s : ℝ) (b : Bit) : 0 < coin s b :=
  div_pos (exp_pos _) (mul_pos zero_lt_two (cosh_pos _))

lemma coin_pmf (s : ℝ) : IsPMF (coin s) := by
  refine ⟨fun b => (coin_pos s b).le, ?_⟩
  have h := cosh_pos s
  rw [mass, Fin.sum_univ_two]
  simp only [coin, spin, if_true, one_ne_zero, if_false, mul_one, mul_neg, ← add_div]
  rw [show exp s + exp (-s) = 2 * cosh s by rw [cosh_eq]; ring]
  exact div_self (by positivity)

lemma coin_entropy (s : ℝ) : 1 - 73/100 * s ^ 2 ≤ H (coin s) := by
  let a := coin s 0
  let b := coin s 1
  have ha : 0 < a := coin_pos s 0
  have hb : 0 < b := coin_pos s 1
  have hab : a + b = 1 := bit_mass (coin_pmf s)
  have hd : log a - log b = 2 * s := by
    have hc : 2 * cosh s ≠ 0 := (mul_pos zero_lt_two (cosh_pos s)).ne'
    simp only [a, b, coin, spin, if_true, one_ne_zero, if_false, mul_one, mul_neg,
      Real.log_div (exp_pos _).ne' hc, Real.log_exp]
    ring
  have hm := log_le_sub_one_of_pos (show 0 < 2 * 2 * a * b by positivity)
  rw [Real.log_mul (by positivity) hb.ne', Real.log_mul (by norm_num) ha.ne',
    Real.log_mul (by norm_num) (by norm_num)] at hm
  have hhalf : 1/2 ≤ 73/100 * log 2 := by linarith [log_two_gt_d9]
  have hlin : log 2 + (a * log a + b * log b) ≤ 73/100 * s ^ 2 * log 2 := by
    have he : 2 * (a * log a + b * log b) =
        log a + log b + (a - b) * (2 * s) := by
      rw [← hd]
      linear_combination (log a + log b) * hab
    nlinarith only [he, hm, sq_nonneg (a - b - s),
      congrArg (fun x => x ^ 2) hab, mul_le_mul_of_nonneg_left hhalf (sq_nonneg s)]
  rw [H_neg (coin_pmf s), Fin.sum_univ_two]
  change 1 - 73/100 * s ^ 2 ≤ -(a * (log a / log 2) + b * (log b / log 2))
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← neg_div,
    le_div_iff₀ (Real.log_pos one_lt_two)]
  linarith

variable {n : ℕ}

def branch (n : ℕ) (s : ℝ) := tensor (fun _ : Fin n => coin s)

def signal (n : ℕ) (s : ℝ) (x : Cube n) := (branch n s x + branch n (-s) x) / 2

lemma branch_pmf (n : ℕ) (s : ℝ) : IsPMF (branch n s) :=
  tensor_pmf (fun _ => coin_pmf s)

lemma signal_pmf (n : ℕ) (s : ℝ) : IsPMF (signal n s) := by
  constructor
  · intro x
    exact div_nonneg (add_nonneg ((branch_pmf n s).nonneg x) ((branch_pmf n (-s)).nonneg x))
      zero_le_two
  · unfold mass signal
    rw [← sum_div, sum_add_distrib, mass_one (branch_pmf n s), mass_one (branch_pmf n (-s))]
    norm_num

def base (n : ℕ) (s : ℝ) := ((2 * cosh s) ^ n)⁻¹

lemma base_pos (n : ℕ) (s : ℝ) : 0 < base n s :=
  inv_pos.mpr (pow_pos (mul_pos zero_lt_two (cosh_pos s)) n)

lemma branch_exp (s : ℝ) (x : Cube n) :
    branch n s x = base n s * exp (s * ∑ i, spin (x i)) := by
  unfold branch tensor coin base
  rw [prod_div_distrib, mul_sum, Real.exp_sum]
  simp only [prod_const, card_univ, Fintype.card_fin]
  ring

lemma signal_cosh (s : ℝ) (x : Cube n) :
    signal n s x = base n s * cosh (s * ∑ i, spin (x i)) := by
  rw [signal, branch_exp, branch_exp, neg_mul, show base n (-s) = base n s by
    simp [base], cosh_eq]
  ring

lemma base_le (s : ℝ) (x : Cube n) : base n s ≤ signal n s x := by
  rw [signal_cosh]
  exact le_mul_of_one_le_right (base_pos n s).le (Real.one_le_cosh _)

lemma signal_pos (s : ℝ) (x : Cube n) : 0 < signal n s x :=
  (base_pos n s).trans_le (base_le s x)


end
end Solution.Signals
