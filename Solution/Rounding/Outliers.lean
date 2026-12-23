import Solution.Rounding.Condition

/-!
# Large marginal likelihood ratios

Separate the log likelihood in excess of log sixteen. The remaining contribution to divergence is controlled
by squared Hellinger distance. The large log likelihoods have a useful
exponential moment under the comparison marginals.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

def spike (a b : ℝ) := if 16 * b < a then log a - log b - log 16 else 0

def cap (K a b : ℝ) := if 16 * b < a then log K else 0

lemma high_mass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 16 * b ≤ a) :
    a ≤ 2 * hsq a b := by
  have h₁ : 4 * √b ≤ √a := by
    nlinarith only [sq_sqrt ha, sq_sqrt hb, h, sqrt_nonneg a, sqrt_nonneg b]
  unfold hsq
  linarith only [sq_sqrt ha, sq_nonneg (√a), sq_nonneg (√b),
    mul_nonneg (sub_nonneg.mpr h₁) (sqrt_nonneg a)]

lemma spike_nn {a b : ℝ} (hb : 0 ≤ b) (h : b = 0 → a = 0) : 0 ≤ spike a b := by
  unfold spike
  split
  · rename_i hh
    have hb' : 0 < b := hb.lt_of_ne (fun he => by have := h he.symm; linarith)
    have he := log_le_log (by positivity : 0 < 16 * b) hh.le
    rw [log_mul (by norm_num) hb'.ne'] at he
    linarith only [he]
  · exact le_rfl

lemma cap_nn {K : ℝ} (hK : 1 ≤ K) (a b : ℝ) : 0 ≤ cap K a b := by
  unfold cap
  split
  · exact log_nonneg hK
  · exact le_rfl

lemma spike_le {K a b : ℝ} (hK : 1 ≤ K) (hb : 0 ≤ b) (h : a ≤ 16 * K^2 * b) :
    spike a b ≤ 2 * cap K a b := by
  unfold spike cap
  split
  · rename_i hh
    have ha : 0 < a := by linarith
    have hb' : 0 < b := hb.lt_of_ne (fun he => by rw [← he, mul_zero] at h; linarith)
    have he := log_le_log ha h
    have hk : 0 < K := by linarith
    rw [log_mul (by positivity) hb'.ne', log_mul (by norm_num) (by positivity), log_pow] at he
    norm_num at he
    linarith
  · simp

lemma spike_moment {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0) :
    b * (exp (spike a b) - 1) ≤ 1 / 16 * (2 * hsq a b) := by
  unfold spike
  split
  · rename_i hh
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := hb.lt_of_ne (fun he => ha'.ne' (h he.symm))
    rw [exp_sub, exp_sub, exp_log ha', exp_log hb', exp_log (by norm_num : (0:ℝ) < 16),
      mul_sub, ← mul_div_assoc, mul_div_cancel₀ _ hb'.ne']
    linarith [high_mass ha hb hh.le]
  · simp [hsq, sq_nonneg]

lemma cap_moment {K a b : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (exp (cap K a b) - 1) ≤ K * (2 * hsq a b) := by
  have hk : 0 < K := by linarith
  unfold cap
  split
  · rename_i hh
    rw [exp_log hk]
    linarith [mul_le_mul_of_nonneg_left (high_mass ha hb hh.le) hk.le]
  · rw [exp_zero, sub_self, mul_zero]
    unfold hsq
    positivity

lemma δ_spike {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    δ a b ≤ 5 * hsq a b + a * spike a b := by
  unfold spike
  split
  · rename_i h
    have he : log 16 ≤ 3 := by
      rw [show (16:ℝ) = 2 ^ 4 by norm_num, log_pow]
      norm_num
      linarith only [log_two_lt_d9]
    unfold δ
    linarith only [high_mass ha hb h.le, h, ha, mul_le_mul_of_nonneg_left he ha]
  · rw [mul_zero, add_zero]
    linarith only [δ_le_hsq_bounded (by norm_num : (2:ℝ) ≤ 4) ha hb
      (by linarith : a ≤ 4 ^ 2 * b)]

variable {Ω : Type} [Fintype Ω] {p q r : Ω → ℝ}

lemma spike_variational (hp : IsPMF p) (hq : IsPMF q) (hr : IsPMF r)
    (h : AbsCont p r) (h' : AbsCont q r) :
    ∑ x, p x * spike (q x) (r x) ≤ divg p r + 1 / 16 * (2 * hell q r) := by
  apply (variational hp hr h (fun x => spike (q x) (r x))).trans
  have he := sum_le_sum (s := univ) fun x _ => spike_moment (hq.nonneg x) (hr.nonneg x) (h' x)
  simp only [mul_sub, mul_one, sum_sub_distrib, one hr, ← mul_sum] at he
  exact add_le_add_right he _

lemma cap_exp {K : ℝ} (hK : 1 ≤ K) (hp : IsPMF p) (hq : IsPMF q) :
    ∑ x, p x * exp (cap K (p x) (q x)) ≤ exp (K * (2 * hell p q)) := by
  have he := sum_le_sum (s := univ) fun x _ => cap_moment hK (hp.nonneg x) (hq.nonneg x)
  simp only [mul_sub, mul_one, sum_sub_distrib, one hp, ← mul_sum] at he
  apply le_trans _ (add_one_le_exp _)
  unfold hell
  linarith only [he]

lemma divergence_spike (hp : IsPMF p) (hq : IsPMF q) :
    divg p q ≤ 5 * hell p q + ∑ x, p x * spike (p x) (q x) := by
  rw [← sum_δ hp hq, hell, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ => δ_spike (hp.nonneg x) (hq.nonneg x)

section Blocks

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p q r : Words n α → ℝ}

def spikes (q p : Words n α → ℝ) (i : Fin n) (v : α) :=
  spike (marg q i v) (marg p i v)

def caps (K : ℝ) (q p : Words n α → ℝ) (i : Fin n) (v : α) :=
  cap K (marg q i v) (marg p i v)

def multi (q p : Words n α → ℝ) (x : Words n α) := ∑ i, spikes q p i (x i)

def level (q p : Words n α → ℝ) := ∑ i, 2 * hell (marg q i) (marg p i)

def margD (q p : Words n α → ℝ) := ∑ i, divg (marg q i) (marg p i)

lemma level_nn (q p : Words n α → ℝ) : 0 ≤ level q p :=
  sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)

lemma margD_le (hq : IsPMF q) (hp : IsPMF p) :
    margD q p ≤ 5 / 2 * level q p + ∑ x, q x * multi q p x := by
  have he := sum_le_sum (s := univ) fun i _ => divergence_spike (marg_pmf hq i) (marg_pmf hp i)
  rw [sum_add_distrib, ← mul_sum] at he
  unfold multi
  rw [marginal_sum, level, ← mul_sum]
  unfold margD spikes
  linarith only [he]

lemma multi_var (hr : IsPMF r) (hq : IsPMF q) (hp : IsPMF p)
    (h : AbsCont r p) (h' : AbsCont q p) :
    ∑ x, r x * multi q p x ≤ margD r p + 1 / 16 * level q p := by
  unfold multi
  rw [marginal_sum, margD, level, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => spike_variational (marg_pmf hr i) (marg_pmf hq i) (marg_pmf hp i)
    (marg_supp hr (supp h (prod_supp hp)) i) (marg_supp hq (supp h' (prod_supp hp)) i)

lemma caps_exp {K : ℝ} (hK : 1 ≤ K) (hq : IsPMF q) (hp : IsPMF p) :
    ∑ x, prodLaw q x * exp (∑ i, caps K q p i (x i)) ≤ exp (K * level q p) := by
  rw [prodLaw, marginal_prod, level, mul_sum, Real.exp_sum]
  exact prod_le_prod (fun i _ =>
    sum_nonneg fun x _ => mul_nonneg ((marg_pmf hq i).nonneg x) (exp_pos _).le)
    (fun i _ => cap_exp hK (marg_pmf hq i) (marg_pmf hp i))

end Blocks

end
end Solution.Rounding
