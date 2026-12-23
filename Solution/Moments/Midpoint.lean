import Solution.Moments.Mixed

/-!
# Transferring midpoint moments to the source law

The mean of a spin sum agrees with its mean under the product of the
marginals. A one-sided exponential test controls a possible drop in the
second moment of its jump. This suffices to bound the midpoint moment
using just total correlation and the marginal entropy deficit.
-/

namespace Solution.Signals
open stoch_to_det Finset Real
noncomputable section

variable {n : ℕ} {r : Cube n → ℝ} {q : Fin n → Bit → ℝ}

def squareMean (r : Cube n → ℝ) (S : Finset (Fin n)) :=
  avg r (fun x => block S x ^ 2)

def dispersion (r : Cube n → ℝ) (S : Finset (Fin n)) :=
  avg (pair r) (fun z => jump S z ^ 2)

lemma dispersion_eq (hr : IsPMF r) (S : Finset (Fin n)) :
    dispersion r S = 2 * squareMean r S - 2 * avg r (block S) ^ 2 := by
  have he (z : Samples n) : jump S z ^ 2 =
      block S z.1 ^ 2 + block S z.2 ^ 2 - 2 * (block S z.1 * block S z.2) := by
    unfold jump
    ring
  unfold dispersion
  simp_rw [he]
  rw [avg_minus, avg_plus, avg_scale, avg_fst hr (fun x => block S x ^ 2),
    avg_snd hr (fun x => block S x ^ 2), avg_pair]
  unfold squareMean
  ring

lemma midMoment_eq (q : Fin n → Bit → ℝ) (S : Finset (Fin n)) :
    midMoment q S = moment q S 2 / 4 + avg (tensor q) (block S) ^ 2 := by
  have he (z : Samples n) : mid S z ^ 2 =
      1/4 * jump S z ^ 2 + block S z.1 * block S z.2 := by
    unfold mid jump
    ring
  unfold midMoment
  simp_rw [he]
  rw [avg_plus, avg_scale, avg_pair]
  unfold moment
  ring

lemma block_avg (S : Finset (Fin n)) (r : Cube n → ℝ) :
    avg r (block S) = ∑ i ∈ S, (marg r i 0 - marg r i 1) := by
  unfold block
  rw [avg_sum r S (fun i x => spin (x i))]
  simp_rw [spin_avg]

lemma midMoment_transfer (hr : IsPMF r) (S : Finset (Fin n)) :
    midMoment (marg r) S =
      squareMean r S - dispersion r S / 2 + moment (marg r) S 2 / 4 := by
  rw [midMoment_eq (marg r), dispersion_eq hr, block_avg, block_avg]
  simp_rw [marg_tensor (marg_pmf hr)]
  ring

lemma exp_negative_sq {t : ℝ} (ht : 0 ≤ t) : exp (-t) ≤ 1 - t + t^2 / 2 := by
  have hh : 0 ≤ 1 - t + t^2 / 2 := by nlinarith [sq_nonneg (t-1)]
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg ht) hh,
    sq_nonneg (t^2)]

lemma dispersion_test (hr : IsPMF r) (S : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    t * (moment (marg r) S 2 - dispersion r S) ≤
      2 * log 2 * tc r + t^2/2 * moment (marg r) S 4 := by
  let Q := tensor (marg r)
  have hQ : IsPMF Q := tensor_pmf (marg_pmf hr)
  have hh := pair_ac (ac_marg hr)
  have he (z : Samples n) :
      t * (pair Q z * jump S z ^ 2 - pair r z * jump S z ^ 2) ≤
        Rounding.δ (pair r z) (pair Q z) + t^2/2 * (pair Q z * jump S z ^ 4) := by
    have hs := Rounding.scalar_var (pair_nonneg hr z) (pair_nonneg hQ z)
      (hh z) (-(t * jump S z ^ 2))
    have ha := mul_le_mul_of_nonneg_left
      (exp_negative_sq (mul_nonneg ht (sq_nonneg (jump S z)))) (pair_nonneg hQ z)
    linarith only [ha, hs]
  have h := sum_le_sum (s := univ) fun z _ => he z
  have hd : ∑ z, Rounding.δ (pair r z) (pair Q z) = log 2 * KL (pair r) (pair Q) :=
    δ_sum (pair_pmf hr) (pair_pmf hQ) hh
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, hd, pair_kl hr (ac_marg hr),
    ← tc_eq_KL hr] at h
  unfold Q at h
  unfold moment dispersion avg
  linarith only [h]

lemma dispersion_drop (hr : IsPMF r) (S : Finset (Fin n)) :
    moment (marg r) S 2 - dispersion r S ≤
      3/20 * S.card + 56 * S.card * tc r := by
  by_cases hz : S.card = 0
  · rw [card_eq_zero.mp hz]
    simp [moment, dispersion, avg, block, jump]
  have hm : (1:ℝ) ≤ S.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have h₀ : 0 < (S.card:ℝ) := by linarith
  have hh : moment (marg r) S 4 ≤ 12 * S.card ^ 2 := by
    apply (fourth_le (marg_pmf hr) S).trans
    linarith only [mul_le_mul_of_nonneg_left (second_le (marg_pmf hr) S)
      (by linarith : 0 ≤ 6 * (S.card:ℝ) - 2), h₀]
  have he := dispersion_test hr S (show 0 ≤ 1/(40*S.card:ℝ) by positivity)
  field_simp at he
  have hc : log 2 ≤ 7/10 := by linarith [log_two_lt_d9]
  apply le_of_mul_le_mul_left _ h₀
  linarith only [he, hh, mul_le_mul_of_nonneg_right hc
    (mul_nonneg (sq_nonneg (S.card:ℝ)) (tc_nonneg hr))]

def loss (r : Cube n → ℝ) (S : Finset (Fin n)) :=
  ∑ i ∈ S, (1 - H (marg r i))

lemma loss_nn (hr : IsPMF r) (S : Finset (Fin n)) : 0 ≤ loss r S :=
  sum_nonneg fun i _ => sub_nonneg.mpr (bit_H_le (marg_pmf hr i))

lemma loss_split (r : Cube n → ℝ) (S : Finset (Fin n)) :
    loss r S + loss r Sᶜ = deficit r := sum_add_sum_compl S _

lemma second_lower (hr : IsPMF r) (S : Finset (Fin n)) :
    2 * S.card - 4 * loss r S ≤ moment (marg r) S 2 := by
  rw [second_moment (marg_pmf hr), loss, show 2 * (S.card:ℝ) = ∑ _i ∈ S, (2:ℝ) by
    simp [mul_comm], mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  unfold energy
  linarith only [bit_var (marg_pmf hr i)]

lemma midMoment_le (hr : IsPMF r) (S : Finset (Fin n)) :
    midMoment (marg r) S ≤ squareMean r S - 17/40 * S.card + deficit r +
      28 * S.card * tc r := by
  rw [midMoment_transfer hr]
  linarith only [dispersion_drop hr S, second_lower hr S, loss_split r S, loss_nn hr Sᶜ]

lemma coin_bias (s : ℝ) : (coin s 0 - coin s 1) ^ 2 ≤ s ^ 2 := by
  have hc := cosh_pos s
  have he : coin s 0 - coin s 1 = sinh s / cosh s := by
    simp only [coin, spin, if_true, one_ne_zero, if_false, mul_one, mul_neg, sinh_eq]
    field_simp
  have hh : cosh s ^ 2 ≤ exp (s ^ 2) := by
    apply (pow_le_pow_left₀ hc.le (cosh_le_exp_half_sq s) 2).trans_eq
    rw [sq, ← exp_add]
    congr 1
    ring
  have ht := one_div_le_one_div_of_le (pow_pos hc 2) hh
  rw [one_div, one_div, ← Real.exp_neg] at ht
  have hu : 1 - s ^ 2 ≤ (cosh s ^ 2)⁻¹ := by linarith [add_one_le_exp (-(s^2))]
  rw [he, div_pow, Real.sinh_sq, sub_div, div_self (pow_ne_zero _ hc.ne'), one_div]
  linarith

lemma branch_square (S : Finset (Fin n)) (s : ℝ) :
    squareMean (branch n s) S ≤ S.card + (S.card:ℝ) ^ 2 * s ^ 2 := by
  have hb : dispersion (branch n s) S ≤ 2 * S.card := second_le (fun _ => coin_pmf s) S
  have ha : avg (branch n s) (block S) = S.card * (coin s 0 - coin s 1) := by
    rw [block_avg]
    have he (i : Fin n) : marg (branch n s) i = coin s := marg_tensor (fun _ => coin_pmf s) i
    simp only [he, sum_const, nsmul_eq_mul]
  rw [dispersion_eq (branch_pmf n s), ha] at hb
  linarith only [hb, mul_le_mul_of_nonneg_left (coin_bias s) (sq_nonneg (S.card:ℝ))]

lemma signal_square (S : Finset (Fin n)) (s : ℝ) :
    squareMean (signal n s) S ≤ S.card + (S.card:ℝ) ^ 2 * s ^ 2 := by
  have he : squareMean (signal n s) S =
      (squareMean (branch n s) S + squareMean (branch n (-s)) S)/2 := by
    simp only [squareMean, avg, signal, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]
  linarith only [he, branch_square S s, branch_square S (-s)]

end
end Solution.Signals
