import Solution.Signal

/-!
# A two-sample test for a hard partition of the shared-sign law

Take two independent samples and exchange their coordinates in a set S.
The difference of the two pair densities is a two-by-two determinant.
For the mixture it factors into hyperbolic sines.
-/

namespace Solution.Signals
open stoch_to_det Finset Real
noncomputable section

variable {n : ℕ}

abbrev Samples (n : ℕ) := Cube n × Cube n

def pair (r : Cube n → ℝ) (z : Samples n) := r z.1 * r z.2

def exchange (S : Finset (Fin n)) (z : Samples n) : Samples n :=
  (fun i => if i ∈ S then z.2 i else z.1 i,
   fun i => if i ∈ S then z.1 i else z.2 i)

lemma exchange_twice (S : Finset (Fin n)) (z : Samples n) :
    exchange S (exchange S z) = z := by
  ext i <;> by_cases hi : i ∈ S <;> simp [exchange, hi]

def exchangeEquiv (S : Finset (Fin n)) : Samples n ≃ Samples n :=
  ⟨exchange S, exchange S, exchange_twice S, exchange_twice S⟩

lemma exchange_tensor (S : Finset (Fin n)) (q : Fin n → Bit → ℝ) (z : Samples n) :
    pair (tensor q) (exchange S z) = pair (tensor q) z := by
  unfold pair tensor
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [exchange, hi, mul_comm]

def block (S : Finset (Fin n)) (x : Cube n) := ∑ i ∈ S, spin (x i)

def jump (S : Finset (Fin n)) (z : Samples n) := block S z.1 - block S z.2

lemma block_sum (S : Finset (Fin n)) (x : Cube n) :
    block S x + block Sᶜ x = ∑ i, spin (x i) := sum_add_sum_compl S _

lemma block_exchange (S : Finset (Fin n)) (z : Samples n) :
    block S (exchange S z).1 = block S z.2 ∧
    block S (exchange S z).2 = block S z.1 ∧
    block Sᶜ (exchange S z).1 = block Sᶜ z.1 ∧
    block Sᶜ (exchange S z).2 = block Sᶜ z.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply sum_congr rfl
    intro i hi
    try rw [Finset.mem_compl] at hi
    simp [exchange, hi]

lemma cosh_det (a b c d : ℝ) :
    cosh (a + b) * cosh (c + d) - cosh (c + b) * cosh (a + d) =
      sinh (a - c) * sinh (b - d) := by
  simp only [Real.cosh_add, Real.sinh_sub]
  ring

lemma density_det (S : Finset (Fin n)) (s : ℝ) (z : Samples n) :
    pair (signal n s) z - pair (signal n s) (exchange S z) =
      base n s ^ 2 * (sinh (s * jump S z) * sinh (s * jump Sᶜ z)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := block_exchange S z
  have h (x : Cube n) :
      signal n s x = base n s * cosh (s * block S x + s * block Sᶜ x) := by
    rw [signal_cosh, ← block_sum S x, mul_add]
  simp only [pair, h, h₁, h₂, h₃, h₄, jump, mul_sub]
  rw [← cosh_det]
  ring


end
end Solution.Signals
