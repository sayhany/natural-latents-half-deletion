import Solution.Cell
import Solution.Rounding.Scalar

/-!
# Detecting the odds of a coordinate exchange

An exchange partitions the space of pairs into orbits of size at most
two. For an invariant reference, the divergence on an orbit bounds the
squared relative difference of the two observed masses. On a hard cell
this difference either has full magnitude or is prescribed by the law.
-/

namespace Solution.Signals
open stoch_to_det Finset Real
noncomputable section

open Solution.Rounding (δ scalar_var)

lemma exp_half_neg : exp (-(1/2)) ≤ 61/100 := by
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  have h : exp (1/2) ^ 2 = exp 1 := by rw [sq, ← exp_add]; norm_num
  nlinarith only [h, exp_one_gt_d9, exp_pos (1/2)]

lemma exp_interpolate {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    2 * exp (-(t/2)) ≤ 2 - 39/50*t := by
  have he := convexOn_exp.2 (Set.mem_univ (-(1/2) : ℝ)) (Set.mem_univ (0 : ℝ))
    ht (sub_nonneg.mpr ht') (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at he
  rw [show t * (-(1/2)) = -(t/2) by ring] at he
  linarith only [he, mul_le_mul_of_nonneg_left exp_half_neg ht]

lemma orbit_cost {a b w v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (ha' : w = 0 → a = 0) (hb' : w = 0 → b = 0)
    (hv : v ^ 2 ≤ 1) (hd : a - b = (a + b) * v) :
    39 / 50 * w * v ^ 2 ≤ δ a w + δ b w := by
  have h₁ := scalar_var ha hw ha' (v - v ^ 2)
  have h₂ := scalar_var hb hw hb' (-v - v ^ 2)
  have h₃ : exp (v - v ^ 2) + exp (-v - v ^ 2) ≤ 2 * exp (-(v ^ 2 / 2)) := by
    rw [exp_sub, exp_sub, ← add_div, div_le_iff₀ (exp_pos _), mul_assoc, ← exp_add,
      show -(v ^ 2 / 2) + v ^ 2 = v ^ 2 / 2 by ring, ← show 2 * cosh v = exp v + exp (-v) by
        rw [cosh_eq]; ring]
    exact mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) zero_le_two
  linarith only [h₁,h₂, congrArg (fun z => z * v) hd,
    mul_le_mul_of_nonneg_left (h₃.trans (exp_interpolate (sq_nonneg _) hv)) hw]

def odds (a b : ℝ) := (a - b) / (a + b)

lemma odds_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : odds a b ^ 2 ≤ 1 := by
  rw [odds, div_pow, div_le_iff₀ (by positivity)]
  nlinarith only [mul_pos ha hb]

lemma observed_odds {a b A B w c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (ha' : w = 0 → a = 0) (hb' : w = 0 → b = 0)
    (hA : 0 < A) (hB : 0 < B)
    (h₁ : a = 0 ∨ a = c * A) (h₂ : b = 0 ∨ b = c * B) :
    39 / 50 * w * odds A B ^ 2 ≤ δ a w + δ b w := by
  have hh := mul_le_mul_of_nonneg_left (odds_le hA hB)
    (show 0 ≤ 39 / 50 * w by positivity)
  rcases h₁ with hz|he
  · rw [show (1 : ℝ) = (-1) ^ 2 by norm_num] at hh
    exact hh.trans (orbit_cost ha hb hw ha' hb' (by norm_num) (by rw [hz]; ring))
  rcases h₂ with hz|he'
  · rw [show (1 : ℝ) = 1 ^ 2 by norm_num] at hh
    exact hh.trans (orbit_cost ha hb hw ha' hb' (by norm_num) (by rw [hz]; ring))
  apply orbit_cost ha hb hw ha' hb' (odds_le hA hB)
  rw [he,he',odds]
  field_simp

lemma δ_sum {Ω : Type} [Fintype Ω] {p q : Ω → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (h : AbsCont p q) :
    ∑ x, δ (p x) (q x) = log 2 * KL p q := by
  have he (x : Ω) : p x * (log (p x) - log (q x)) = log 2 * (p x * lg (p x / q x)) := by
    by_cases hx : p x = 0
    · simp [hx]
    have hl := (log_pos one_lt_two).ne'
    rw [lg_eq_log_div, log_div hx (mt (h x) hx)]
    field_simp
  simp only [δ, sum_add_distrib, sum_sub_distrib, mass_one hp, mass_one hq, sub_add_cancel,
    he, KL, mul_sum]

variable {n : ℕ} {r : Cube n → ℝ}

def contrast (S : Finset (Fin n)) (s : ℝ) (z : Samples n) :=
  odds (pair (signal n s) z) (pair (signal n s) (exchange S z))

lemma contrast_cost (S : Finset (Fin n)) {s : ℝ} (hr : IsPMF r)
    (hc : IsCell (signal n s) r) :
    39 / 50 * (∑ z, pair (tensor (marg r)) z * contrast S s z ^ 2) ≤
      4 * log 2 * tc r := by
  let Q := tensor (marg r)
  let err := fun z => δ (pair r z) (pair Q z)
  have hQ : IsPMF Q := tensor_pmf (marg_pmf hr)
  have hs : AbsCont (pair r) (pair Q) := pair_ac (ac_marg hr)
  have hp (z : Samples n) : 0 < pair (signal n s) z :=
    mul_pos (signal_pos s z.1) (signal_pos s z.2)
  obtain ⟨a, ha⟩ := hc
  have he (z : Samples n) :
      39 / 50 * (pair Q z * contrast S s z ^ 2) ≤ err z + err (exchange S z) := by
    have hq : pair Q (exchange S z) = pair Q z := exchange_tensor S _ z
    unfold err
    rw [hq, ← mul_assoc]
    exact observed_odds (pair_nonneg hr z) (pair_nonneg hr _) (pair_nonneg hQ z)
      (hs z) (fun hx => hs _ (hq.trans hx)) (hp z) (hp _) (cell_pair ha z)
      (cell_pair ha (exchange S z))
  have h := sum_le_sum (s := univ) fun z _ => he z
  have ht : ∑ z, err (exchange S z) = ∑ z, err z := Equiv.sum_comp (exchangeEquiv S) err
  have hd : ∑ z, err z = log 2 * KL (pair r) (pair Q) :=
    δ_sum (pair_pmf hr) (pair_pmf hQ) hs
  rw [← mul_sum, sum_add_distrib, ht, hd, pair_kl hr (ac_marg hr), ← tc_eq_KL hr] at h
  unfold Q at h
  linarith only [h]

end
end Solution.Signals
