import Solution.Rounding.Prune

/-!
# A low total correlation part of a low-budget law

Use a threshold K with K cubed times the budget bound equal to 4/3. The cost
of a removed entry is proportional to log K. Thus the mass discarded,
even times the log of the reciprocal budget, is small.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

variable {Ω : Type} [Fintype Ω] {p q r : Ω → ℝ}
variable [DecidableEq Ω]

lemma light_cost (V : NLatent p) {K : ℝ} (hk : 0 < K)
    (v : V.ι) (hv : V.prior v ≠ 0) :
    (log K - 1) * prob (V.comp v) (light V K v)ᶜ ≤ divg (V.comp v) p := by
  have h := mixture_supp V hv
  have hq := V.comp_isPMF v
  have hp := mixture_pmf V
  rw [← sum_δ hq hp, prob, mul_sum]
  have he : ∑ x ∈ (light V K v)ᶜ, δ (V.comp v x) (p x) ≤ ∑ x, δ (V.comp v x) (p x) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
      δ_nonneg (hq.nonneg x) (hp.nonneg x) (h x)
  apply le_trans _ he
  apply sum_le_sum
  intro x hx
  simp only [light, mem_compl, mem_filter, mem_univ, true_and, not_le] at hx
  have ha := (mul_nonneg hk.le (hp.nonneg x)).trans_lt hx
  have hb := (hp.nonneg x).lt_of_ne (Ne.symm (mt (h x) ha.ne'))
  have hh := log_le_log (mul_pos hk hb) hx.le
  rw [log_mul hk.ne' hb.ne'] at hh
  unfold δ
  linarith only [mul_le_mul_of_nonneg_left hh ha.le, hb]

lemma threshold {b : ℝ} (hb : 0 < b) (hs : 384 * b ≤ 1) :
    ∃ K : ℝ, 8 ≤ K ∧ 2 ≤ log K ∧ K ^ 3 * b = 4 / 3 ∧ -log b ≤ 3 * log K := by
  let K := exp ((log (4/3) - log b) / 3)
  have hk : 0 < K := exp_pos _
  have he : K ^ 3 * b = 4 / 3 := by
    rw [show K ^ 3 = exp (log (4/3) - log b) by
      unfold K
      rw [← exp_nat_mul]
      congr 1
      norm_num
      ring]
    rw [exp_sub, exp_log hb, exp_log (by norm_num : (0:ℝ) < 4/3), div_mul_cancel₀ _ hb.ne']
  have hh : 8 ≤ K := le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hk.le
    (le_of_mul_le_mul_right (by linarith only [hs, he] : 8^3 * b ≤ K^3 * b) hb)
  refine ⟨K, hh, ?_, he, ?_⟩
  · rw [le_log_iff_exp_le hk]
    have h₂ : exp 2 = exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h₂]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  · unfold K
    rw [log_exp]
    linarith only [log_nonneg (by norm_num : (1:ℝ) ≤ 4 / 3)]

lemma tail_scale {K b : ℝ} (hK : 8 ≤ K) (ht : K ^ 3 * b = 4 / 3) (hb : 0 < b) :
    16 * K * b ≤ 1 / 3 ∧ 16 * K * b * √K ≤ 1 := by
  have hk : 0 < K := by linarith
  have he : 16 * K * b ≤ 1 / 3 := by
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hK 2
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_pos hk hb).le, ht]
  refine ⟨he, ?_⟩
  have hs : 384 * b ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hK 3) hb.le, ht]
  have hh : (16 * K * b * √K)^2 ≤ 1 := by
    rw [mul_pow, sq_sqrt hk.le]
    linarith only [hs, congrArg (fun x => x * b) ht]
  nlinarith only [hh, sq_nonneg (16 * K * b * √K - 1)]

section Words

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p q r : Words n α → ℝ}

lemma discarded_cost (V : NLatent p) {K : ℝ} (hK : 0 < K) :
    (log K - 1) * discarded V (light V K) ≤ budget V := by
  rw [discarded, mul_sum]
  simp_rw [mul_left_comm (log K - 1) (V.prior _)]
  exact mixture_le V fun v hv =>
    (light_cost V hK v hv).trans (le_add_of_nonneg_right (total_nonneg (V.comp_isPMF v)))

lemma trimmed_total (V : NLatent p) {G : V.ι → Finset (Words n α)} {K b : ℝ}
    (hK : 8 ≤ K) (ht : K ^ 3 * b = 4/3) (hb : 0 < b) (hs : budget V ≤ b)
    (hm : discarded V G ≤ 2 * b) (hc : 99 / 100 ≤ retained V G) (hg : regular V G K) :
    retained V G * total (trimmed V G) ≤ 1700 * b := by
  have hc' : 0 < retained V G := by linarith
  let W := cut V G hc'
  have hk : 0 ≤ K := by linarith
  have hr : 1 ≤ √K := by nlinarith only [sq_sqrt hk, sqrt_nonneg K, hK]
  have hs' : 384 * b ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hK 3) hb.le, ht]
  have hc₀ : sourceBudget W p ≤ 81 / 10 * b := by
    apply le_of_mul_le_mul_left _ hc'
    unfold W
    linarith only [cut_cost V G hc', hm, hs, mul_le_mul_of_nonneg_right hc hb.le, hb]
  have hd : divg (trimmed V G) p ≤ 3 * b := by
    apply le_of_mul_le_mul_left _ hc'
    linarith only [trim_divg V G hc', hm, mul_le_mul_of_nonneg_right hc hb.le, hb]
  obtain ⟨u, hu, hh⟩ := exists_reference V
  let C := core p (tensor u)
  have he₀ : prob p Cᶜ ≤ 4 * b :=
    (core_small (mixture_pmf V) (tensor_pmf hu)).trans (by linarith only [hh, hs])
  have he : prob (trimmed V G) Cᶜ ≤ 81 / 20 * b := by
    have ha : retained V G * prob (trimmed V G) Cᶜ ≤ prob p Cᶜ := by
      rw [prob, prob, mul_sum]
      exact sum_le_sum fun x _ => (trim_mul V G hc' x).le.trans (kept_le V G x)
    apply le_of_mul_le_mul_left _ hc'
    linarith only [ha, he₀, mul_le_mul_of_nonneg_right hc hb.le, hb]
  have hreg := regular_bound V hk hg hc'
  have htail (v : W.ι) (hv : W.prior v ≠ 0) : prob (W.comp v) Cᶜ ≤ 16 * K * b := by
    have h : ∀ x, W.comp v x ≤ 4 * K * p x := fun x => (hreg v hv x).1
    apply (prob_ratio h Cᶜ).trans
    linarith only [mul_le_mul_of_nonneg_left he₀ hk]
  have hh₁ (v : W.ι) (hv : W.prior v ≠ 0) (x : Words n α) :
      W.comp v x ≤ 16 * (√K) ^ 2 * trimmed V G x := by
    rw [sq_sqrt hk]
    exact (hreg v hv x).2
  obtain ⟨h₁,h₂⟩ := tail_scale hK ht hb
  have hh₂ (v : W.ι) (hv : W.prior v ≠ 0) : 2 / 3 ≤ prob (W.comp v) C := by
    linarith only [prob_add (W.comp_isPMF v) C, htail v hv, h₁]
  have hh₃ (v : W.ι) (hv : W.prior v ≠ 0) : prob (W.comp v) Cᶜ * √K ≤ 1 :=
    (mul_le_mul_of_nonneg_right (htail v hv) (sqrt_nonneg K)).trans h₂
  have hb₀ := bounded_mixture W (mixture_pmf V) hu (trim_supp V G) hr hh₁ hh₂ hh₃ hb hs'
    (hh.trans hs) hc₀ hd he
  exact (mul_le_of_le_one_left (total_nonneg (mixture_pmf W))
    (by linarith only [retained_add V G, discarded_nn V G])).trans hb₀

lemma good_part (V : NLatent p) {b : ℝ} (hb : 0 < b) (hs : budget V ≤ b)
    (hs' : 384 * b ≤ 1) :
    ∃ G, 1 / 2 ≤ retained V G ∧ discarded V G ≤ 2 * b ∧
      discarded V G * (-log b) ≤ 12 * b ∧
      retained V G * total (trimmed V G) ≤ 1700 * b := by
  obtain ⟨K, hK, hl, ht, he⟩ := threshold hb hs'
  obtain ⟨G, hd, hg⟩ := prune V K
  have hc := discarded_cost V (by linarith : 0 < K)
  have h₁ : (log K - 1) * discarded V G ≤ 2 * b := by
    linarith only [hs, hc, mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ log K - 1)]
  have hm : discarded V G ≤ 2 * b := by
    linarith only [h₁, mul_le_mul_of_nonneg_right hl (discarded_nn V G)]
  have ha : 99 / 100 ≤ retained V G := by linarith only [retained_add V G, hm, hs']
  refine ⟨G, by linarith only [ha], hm, ?_, trimmed_total V hK ht hb hs hm ha hg⟩
  linarith only [hm, h₁, mul_le_mul_of_nonneg_left he (discarded_nn V G)]

end Words

end
end Solution.Rounding
