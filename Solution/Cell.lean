import Solution.Rectangle
import Solution.Hard

/-!
# The test on a deterministic cell

Each positive word pair has the same rescaling of its original mass.
The divergence of two independent samples from the product reference
is twice the divergence for one sample.
-/

namespace Solution.Signals
open stoch_to_det Finset
noncomputable section

variable {n : ℕ} {r : Cube n → ℝ}

lemma cell_pair {s a : ℝ} (h : ∀ x, r x = 0 ∨ r x = a * signal n s x) (z : Samples n) :
    pair r z = 0 ∨ pair r z = a ^ 2 * pair (signal n s) z := by
  unfold pair
  rcases h z.1 with h₁ | h₁
  · exact Or.inl (by rw [h₁, zero_mul])
  rcases h z.2 with h₂ | h₂
  · exact Or.inl (by rw [h₂, mul_zero])
  right
  rw [h₁, h₂]
  ring

lemma pair_nonneg (hr : IsPMF r) (z : Samples n) : 0 ≤ pair r z :=
  mul_nonneg (hr.nonneg _) (hr.nonneg _)

lemma pair_sum (hr : IsPMF r) (f g : Cube n → ℝ) :
    ∑ z, pair r z * (f z.1 + g z.2) = (∑ x, r x * f x) + ∑ x, r x * g x := by
  rw [Fintype.sum_prod_type]
  have he (x y : Cube n) :
      pair r (x,y) * (f x + g y) = (r x * f x) * r y + r x * (r y * g y) := by
    simp only [pair]
    ring
  simp only [he, sum_add_distrib, ← mul_sum, ← sum_mul, mass_one hr, one_mul, mul_one]

lemma pair_pmf (hr : IsPMF r) : IsPMF (pair r) := by
  refine ⟨pair_nonneg hr, ?_⟩
  simp [mass, Fintype.sum_prod_type, pair, ← mul_sum, mass_one hr]

lemma pair_ac {q : Cube n → ℝ} (hac : AbsCont r q) : AbsCont (pair r) (pair q) := by
  intro z hz
  unfold pair at *
  exact mul_eq_zero.mpr ((mul_eq_zero.mp hz).imp (hac _) (hac _))

lemma pair_kl (hr : IsPMF r) {q : Cube n → ℝ} (hac : AbsCont r q) :
    KL (pair r) (pair q) = 2 * KL r q := by
  let f := fun x => lg (r x / q x)
  rw [two_mul, KL, KL]
  change _ = (∑ x, r x * f x) + ∑ x, r x * f x
  rw [← pair_sum hr f f]
  apply sum_congr rfl
  intro z _
  by_cases h : pair r z = 0
  · simp [h]
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp h
  have h₃ := mt (hac z.1) h₁
  have h₄ := mt (hac z.2) h₂
  unfold pair f lg
  rw [mul_div_mul_comm, Real.logb_mul (div_ne_zero h₁ h₃) (div_ne_zero h₂ h₄)]


end
end Solution.Signals
