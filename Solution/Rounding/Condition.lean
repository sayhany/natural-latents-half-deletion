import Solution.Rounding.Product

/-!
# Conditioning and divergence on an event

The bound for a restriction costs the reference mass of the discarded
event. In particular it is dimension independent, even when used with a
product reference.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

variable {Ω : Type} [Fintype Ω] {p q r : Ω → ℝ}
variable [DecidableEq Ω]

def prob (p : Ω → ℝ) (S : Finset Ω) := ∑ x ∈ S, p x

lemma prob_nn (hp : IsPMF p) (S : Finset Ω) : 0 ≤ prob p S :=
  sum_nonneg fun x _ => hp.nonneg x

lemma prob_add (hp : IsPMF p) (S : Finset Ω) : prob p S + prob p Sᶜ = 1 :=
  (sum_add_sum_compl S p).trans (one hp)

lemma prob_le (hp : IsPMF p) (S : Finset Ω) : prob p S ≤ 1 :=
  (le_add_of_nonneg_right (prob_nn hp Sᶜ)).trans_eq (prob_add hp S)

lemma prob_zero (hp : IsPMF p) {S : Finset Ω} (h : prob p S = 0) {x : Ω} (hx : x ∈ S) :
    p x = 0 := le_antisymm ((single_le_sum (fun y _ => hp.nonneg y) hx).trans_eq h) (hp.nonneg x)

def given (p : Ω → ℝ) (S : Finset Ω) (x : Ω) :=
  if prob p S = 0 then p x else if x ∈ S then p x / prob p S else 0

lemma given_pmf (hp : IsPMF p) (S : Finset Ω) : IsPMF (given p S) := by
  by_cases hz : prob p S = 0
  · rw [show given p S = p by ext; simp [given, hz]]
    exact hp
  refine ⟨fun x => ?_, ?_⟩
  · simp only [given, if_neg hz]
    split
    · exact div_nonneg (hp.nonneg x) (prob_nn hp S)
    · exact le_rfl
  unfold mass
  simp only [given, if_neg hz, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
  exact div_self hz

lemma given_mul (hp : IsPMF p) (S : Finset Ω) (x : Ω) :
    prob p S * given p S x = if x ∈ S then p x else 0 := by
  by_cases hz : prob p S = 0
  · rw [hz, zero_mul]
    split
    · exact (prob_zero hp hz (by assumption)).symm
    · rfl
  by_cases hx : x ∈ S <;> simp [given, hz, hx, mul_div_cancel₀]

lemma given_bound (hp : IsPMF p) (S : Finset Ω) (x : Ω) :
    prob p S * given p S x ≤ p x := by
  rw [given_mul hp]
  split
  · exact le_rfl
  · exact hp.nonneg x

lemma given_mean (hp : IsPMF p) (S : Finset Ω) (f : Ω → ℝ) :
    prob p S * (∑ x, given p S x * f x) = ∑ x ∈ S, p x * f x := by
  simp only [mul_sum, ← mul_assoc, given_mul hp, ite_mul, zero_mul,
    ← sum_filter, filter_mem_eq_inter, univ_inter]

lemma given_supp (p : Ω → ℝ) (S : Finset Ω) : AbsCont (given p S) p := by
  intro x hx
  simp [given, hx]

lemma given_supp_on (hp : IsPMF p) {S : Finset Ω} (hs : 0 < prob p S)
    (h : ∀ x ∈ S, q x = 0 → p x = 0) : AbsCont (given p S) q := by
  intro x hx
  by_cases hi : x ∈ S
  · exact (mul_eq_zero.mp ((given_mul hp S x).trans ((if_pos hi).trans (h x hi hx)))).resolve_left hs.ne'
  · simp [given, hs.ne', hi]

lemma given_divg (hp : IsPMF p) (S : Finset Ω) (q : Ω → ℝ) :
    prob p S * divg (given p S) q =
      (∑ x ∈ S, p x * (log (p x) - log (q x))) - prob p S * log (prob p S) := by
  rw [divg, given_mean hp, prob, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases hz : p x = 0
  · simp [hz]
  have hs : prob p S ≠ 0 := fun h => hz (prob_zero hp h hx)
  rw [given, if_neg hs, if_pos hx, log_div hz hs]
  unfold prob
  ring

lemma given_divg_le (hp : IsPMF p) (hq : IsPMF q) (S : Finset Ω) :
    prob p S * divg (given p S) q ≤ (∑ x ∈ S, δ (p x) (q x)) + prob q Sᶜ := by
  rw [given_divg hp, show (∑ x ∈ S, δ (p x) (q x)) =
      (∑ x ∈ S, p x * (log (p x) - log (q x))) - prob p S + prob q S by
    simp [δ, sum_sub_distrib, sum_add_distrib, prob]]
  have he := weighted_log (prob_nn hp S) zero_le_one (by norm_num)
  rw [log_one] at he
  linarith only [he, prob_add hq S]

lemma given_cost (hp : IsPMF p) (hq : IsPMF q) (h : AbsCont p q) (S : Finset Ω) :
    prob p S * divg (given p S) q ≤ 8 / 5 * (divg p q + prob p Sᶜ) := by
  apply (given_divg_le hp hq S).trans
  have he := sum_le_sum (s := Sᶜ) fun x _ => reference_mass (hp.nonneg x) (hq.nonneg x) (h x)
  rw [← mul_sum, sum_add_distrib] at he
  have hs : 0 ≤ ∑ x ∈ S, δ (p x) (q x) :=
    sum_nonneg fun x _ => δ_nonneg (hp.nonneg x) (hq.nonneg x) (h x)
  rw [← sum_δ hp hq, ← sum_add_sum_compl S (fun x => δ (p x) (q x))]
  unfold prob
  linarith only [hs, he]

lemma given_product_cost {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {p : Words n α → ℝ} (hp : IsPMF p) (S : Finset (Words n α)) :
    prob p S * total (given p S) ≤ 8 / 5 * (total p + prob p Sᶜ) :=
  (mul_le_mul_of_nonneg_left (total_le (given_pmf hp S) (marg_pmf hp)
    (supp (given_supp p S) (prod_supp hp))) (prob_nn hp S)).trans
    (given_cost hp (prod_pmf hp) (prod_supp hp) S)

end
end Solution.Rounding
