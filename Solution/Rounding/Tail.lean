import Solution.Rounding.Outliers

/-!
# The cost of simultaneous large likelihood ratios

For ratios bounded by sixteen times K squared, one exceptional coordinate can be paid for using
the full source law. Pay for the remaining coordinates using the product
of the component marginals. Discounting its exponential moment by K and
by exp(K times the level) keeps the cost proportional to the level, even
when the number of coordinates is unbounded.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

def solo {n : ℕ} (z : Fin n → ℝ) := log (1 + ∑ i, (exp (z i) - 1))

def others (K L s : ℝ) := log (1 + (exp s - 1) / (K * exp (K * L)))

section Tests

variable {n : ℕ} {z y : Fin n → ℝ} {K L s : ℝ}

lemma solo_pos (hz : ∀ i, 0 ≤ z i) : 1 ≤ 1 + ∑ i, (exp (z i) - 1) :=
  le_add_of_nonneg_right <| sum_nonneg fun i _ => sub_nonneg.mpr (one_le_exp_iff.mpr (hz i))

lemma solo_nn (hz : ∀ i, 0 ≤ z i) : 0 ≤ solo z := log_nonneg (solo_pos hz)

lemma solo_ge (hz : ∀ i, 0 ≤ z i) (i : Fin n) : z i ≤ solo z := by
  have h : exp (z i) - 1 ≤ ∑ j, (exp (z j) - 1) :=
    single_le_sum (fun j _ => sub_nonneg.mpr (one_le_exp_iff.mpr (hz j))) (mem_univ i)
  rw [solo, le_log_iff_exp_le (zero_lt_one.trans_le (solo_pos hz))]
  linarith

lemma others_pos (hK : 1 ≤ K) (hs : 0 ≤ s) :
    1 ≤ 1 + (exp s - 1) / (K * exp (K * L)) :=
  le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hs))
    (mul_nonneg (by linarith) (exp_pos _).le))

lemma others_nn (hK : 1 ≤ K) (hs : 0 ≤ s) : 0 ≤ others K L s :=
  log_nonneg (others_pos hK hs)

lemma others_ge (hK : 1 ≤ K) (hL : 0 ≤ L) (hs : 0 ≤ s) :
    s - log K - K * L ≤ others K L s := by
  have hk := zero_lt_one.trans_le hK
  have hd := one_le_mul_of_one_le_of_one_le hK (one_le_exp_iff.mpr (mul_nonneg hk.le hL))
  rw [others, le_log_iff_exp_le (zero_lt_one.trans_le (others_pos hK hs)),
    exp_sub, exp_sub, exp_log hk]
  field_simp
  linarith

lemma point_test (hK : 1 ≤ K) (hL : 0 ≤ L) (hz : ∀ i, 0 ≤ z i)
    (hy : ∀ i, z i ≤ 2 * y i) (h : ∀ i, z i ≠ 0 → y i = log K) :
    ∑ i, z i ≤ solo z + 2 * others K L (∑ i, y i) + 2 * K * L := by
  have hs : 0 ≤ ∑ i, y i := sum_nonneg fun i _ => by linarith only [hz i, hy i]
  by_cases he : ∀ i, z i = 0
  · rw [sum_eq_zero (fun i _ => he i)]
    linarith only [solo_nn hz, others_nn (L := L) hK hs, mul_nonneg (zero_le_one.trans hK) hL]
  obtain ⟨i, hi⟩ := not_forall.mp he
  have hb : ∑ j ∈ univ.erase i, z j ≤ 2 * ∑ j ∈ univ.erase i, y j := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => hy j
  have ht := others_ge hK hL hs
  linarith only [hb, ht, sum_erase_add univ y (mem_univ i), sum_erase_add univ z (mem_univ i),
    solo_ge hz i, h i hi]

end Tests

lemma others_var {Ω : Type} [Fintype Ω] {q r : Ω → ℝ}
    (hq : IsPMF q) (hr : IsPMF r) (h : AbsCont q r)
    {K L : ℝ} (hK : 1 ≤ K) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x)
    (he : ∑ x, r x * exp (f x) ≤ exp (K * L)) :
    ∑ x, q x * others K L (f x) ≤ divg q r + L := by
  apply (variational hq hr h (fun x => others K L (f x))).trans
  have hx (x : Ω) : exp (others K L (f x)) = 1 + (exp (f x) - 1) / (K * exp (K * L)) :=
    exp_log (zero_lt_one.trans_le (others_pos hK (hf x)))
  simp only [hx, mul_add, mul_one, ← mul_div_assoc, mul_sub, sum_add_distrib, ← sum_div,
    sum_sub_distrib, one hr]
  have hk := zero_lt_one.trans_le hK
  have ht : (exp (K * L) - 1) / (K * exp (K * L)) ≤ L := by
    have hb := mul_le_mul_of_nonneg_right (add_one_le_exp (-(K * L))) (exp_pos (K * L)).le
    rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at hb
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hu := (div_le_div_of_nonneg_right (sub_le_sub_right he 1)
    (mul_nonneg hk.le (exp_pos _).le)).trans ht
  linarith only [hu]

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p q r : Words n α → ℝ}

lemma spikes_nn (hq : IsPMF q) (hp : IsPMF p) (h : AbsCont q p)
    (x : Words n α) (i : Fin n) : 0 ≤ spikes q p i (x i) :=
  spike_nn ((marg_pmf hp i).nonneg _) (marg_supp hq (supp h (prod_supp hp)) i _)

lemma solo_var (hq : IsPMF q) (hp : IsPMF p) (h : AbsCont q p) :
    ∑ x, q x * solo (fun i => spikes q p i (x i)) ≤ divg q p + 1 / 16 * level q p := by
  apply (variational hq hp h (fun x => solo (fun i => spikes q p i (x i)))).trans
  have hx (x : Words n α) : exp (solo (fun i => spikes q p i (x i))) =
      1 + ∑ i, (exp (spikes q p i (x i)) - 1) :=
    exp_log (zero_lt_one.trans_le (solo_pos (spikes_nn hq hp h x)))
  simp only [hx, mul_add, mul_one, sum_add_distrib, one hp, add_sub_cancel_left]
  rw [marginal_sum p (fun i v => exp (spikes q p i v) - 1)]
  apply add_le_add_right
  unfold level hell
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun v _ => spike_moment ((marg_pmf hq i).nonneg v)
    ((marg_pmf hp i).nonneg v) (marg_supp hq (supp h (prod_supp hp)) i v)

lemma tail_estimate {K : ℝ} (hq : IsPMF q) (hp : IsPMF p) (hK : 1 ≤ K)
    (h : ∀ x, q x ≤ 16 * K ^ 2 * p x) (E : Finset (Words n α)) (he : prob q E * K ≤ 1) :
    ∑ x ∈ E, q x * multi q p x ≤ divg q p + 2 * total q + (4 + 1/16) * level q p := by
  let L := level q p
  let f (x : Words n α) := solo (fun i => spikes q p i (x i))
  let t (x : Words n α) := ∑ i, caps K q p i (x i)
  have ht (x : Words n α) : 0 ≤ t x := sum_nonneg fun i _ => cap_nn hK _ _
  have hc := supp_le hq h
  have hl : 0 ≤ L := level_nn _ _
  have h₁ : (∑ x ∈ E, q x * f x) ≤ divg q p + 1 / 16 * L :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
      mul_nonneg (hq.nonneg x) (solo_nn (spikes_nn hq hp hc x)))).trans (solo_var hq hp hc)
  have h₂ : (∑ x ∈ E, q x * others K L (t x)) ≤ total q + L :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
      mul_nonneg (hq.nonneg x) (others_nn hK (ht x)))).trans
        (others_var hq (prod_pmf hq) (prod_supp hq) hK ht (caps_exp hK hq hp))
  have hpt (x : Words n α) : multi q p x ≤ f x + 2 * others K L (t x) + 2 * K * L := by
    apply point_test hK hl (spikes_nn hq hp hc x)
      (fun i => spike_le hK ((marg_pmf hp i).nonneg _) (marg_le h i _))
    intro i hi
    unfold spikes spike at hi
    unfold cap
    split
    · rfl
    · simp [*] at hi
  have ha := sum_le_sum (s := E) fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hq.nonneg x)
  simp only [mul_add, mul_left_comm (q _) (2 : ℝ), sum_add_distrib, ← sum_mul, ← mul_sum] at ha
  change _ ≤ _ + _ + prob q E * (2 * K * L) at ha
  change _ ≤ _ + _ + (4 + 1/16) * L
  linarith only [ha, h₁, h₂, mul_le_mul_of_nonneg_right he hl]

end
end Solution.Rounding
