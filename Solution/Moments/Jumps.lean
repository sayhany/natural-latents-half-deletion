import Solution.Moments.Exchange

/-!
# Second and fourth moments of block jumps

Swapping a single coordinate reverses its jump. All terms odd in that
jump cancel, even after weighting by any invariant function.
-/

namespace Solution.Signals
open stoch_to_det Finset Real
noncomputable section

variable {n : ℕ} {q : Fin n → Bit → ℝ} {S : Finset (Fin n)} {i : Fin n}

def step (i : Fin n) (z : Samples n) := jump {i} z

def energy (q : Fin n → Bit → ℝ) (i : Fin n) := 8 * q i 0 * q i 1

def moment (q : Fin n → Bit → ℝ) (S : Finset (Fin n)) (k : ℕ) :=
  avg (pair (tensor q)) (fun z => jump S z ^ k)

lemma step_eq (i : Fin n) (z : Samples n) :
    step i z = spin (z.1 i) - spin (z.2 i) := by simp [step, jump, block]

lemma jump_sum (S : Finset (Fin n)) (z : Samples n) : jump S z = ∑ i ∈ S, step i z := by
  simp only [step_eq, sum_sub_distrib, jump, block]

lemma jump_erase (hi : i ∈ S) (z : Samples n) :
    jump S z = step i z + jump (S.erase i) z := by
  rw [jump_sum, jump_sum, add_sum_erase _ (fun j => step j z) hi]

lemma jump_same (hi : i ∉ S) (z : Samples n) : jump S (exchange {i} z) = jump S z := by
  apply sees_jump <;> intro j hj <;>
    simp [exchange, show j ≠ i by rintro rfl; contradiction]

lemma neg_step (i : Fin n) (z : Samples n) : step i (exchange {i} z) = -step i z := by
  simp [step_eq, exchange]

lemma step_four (i : Fin n) (z : Samples n) : step i z ^ 4 = 4 * step i z ^ 2 := by
  rw [step_eq]
  have h (a b : Bit) : (spin a - spin b) ^ 4 = 4 * (spin a - spin b) ^ 2 := by
    fin_cases a <;> fin_cases b <;> norm_num [spin]
  exact h _ _

lemma energy_nn (hq : ∀ i, IsPMF (q i)) (i : Fin n) : 0 ≤ energy q i :=
  mul_nonneg (mul_nonneg (by norm_num) ((hq i).nonneg _)) ((hq i).nonneg _)

lemma energy_le (hq : ∀ i, IsPMF (q i)) (i : Fin n) : energy q i ≤ 2 := by
  unfold energy
  nlinarith only [sq_nonneg (q i 0 - q i 1), congrArg (fun a => a^2) (bit_mass (hq i))]

lemma spin_avg {r : Cube n → ℝ} (i : Fin n) :
    avg r (fun x => spin (x i)) = marg r i 0 - marg r i 1 := by
  have h := sum_push_mul (coordinateView i) r spin
  rw [Fin.sum_univ_two] at h
  rw [show spin 0 = 1 by rfl, show spin 1 = -1 by rfl, mul_one, mul_neg, mul_one,
    ← sub_eq_add_neg] at h
  exact h.symm

lemma spin_sq (b : Bit) : spin b ^ 2 = 1 := by unfold spin; split <;> norm_num

lemma step_second (hq : ∀ i, IsPMF (q i)) (i : Fin n) :
    avg (pair (tensor q)) (fun z => step i z ^ 2) = energy q i := by
  have he (z : Samples n) : step i z ^ 2 = 2 - 2 * (spin (z.1 i) * spin (z.2 i)) := by
    rw [step_eq]
    linarith only [spin_sq (z.1 i), spin_sq (z.2 i)]
  simp_rw [he]
  rw [avg_minus, avg_fix (pair_pmf (tensor_pmf hq)), avg_scale,
    avg_pair _ (fun x => spin (x i)) (fun x => spin (x i)), spin_avg, marg_tensor hq]
  unfold energy
  linarith only [congrArg (fun a => a ^ 2) (bit_mass (hq i))]

lemma split_jump (q : Fin n → Bit → ℝ) (S : Finset (Fin n)) (f : Samples n → ℝ) :
    avg (pair (tensor q)) (fun z => jump S z * f z) =
      ∑ i ∈ S, avg (pair (tensor q)) (fun z => step i z * f z) := by
  simp_rw [jump_sum, sum_mul]
  exact avg_sum _ S (fun i z => step i z * f z)

lemma cancel_step (q : Fin n → Bit → ℝ) (hi : i ∈ S)
    {f : Samples n → ℝ} (hf : ∀ z, f (exchange {i} z) = f z) :
    avg (pair (tensor q)) (fun z => step i z * (jump S z * f z)) =
      avg (pair (tensor q)) (fun z => step i z ^ 2 * f z) := by
  let F := fun z => step i z * (jump S z * f z)
  have he (z : Samples n) : F z + F (exchange {i} z) = 2 * (step i z ^ 2 * f z) := by
    simp only [F, neg_step, jump_erase hi, jump_same (notMem_erase i S), hf]
    ring
  have h := avg_congr (pair (tensor q)) he
  rw [avg_plus, avg_exchange, avg_scale] at h
  change avg (pair (tensor q)) F = _
  linarith only [h]

lemma weighted_second (q : Fin n → Bit → ℝ) (S : Finset (Fin n)) (f : Samples n → ℝ)
    (hf : ∀ i ∈ S, ∀ z, f (exchange {i} z) = f z) :
    avg (pair (tensor q)) (fun z => jump S z ^ 2 * f z) =
      ∑ i ∈ S, avg (pair (tensor q)) (fun z => step i z ^ 2 * f z) := by
  simp only [sq, mul_assoc]
  rw [split_jump _ S]
  apply sum_congr rfl
  intro i hi
  simpa only [sq, mul_assoc] using cancel_step q hi (hf i hi)

lemma second_moment (hq : ∀ i, IsPMF (q i)) (S : Finset (Fin n)) :
    moment q S 2 = ∑ i ∈ S, energy q i := by
  simpa only [mul_one, step_second hq, moment] using
    weighted_second q S (fun _ => 1) (fun _ _ _ => rfl)

lemma second_le (hq : ∀ i, IsPMF (q i)) (S : Finset (Fin n)) :
    moment q S 2 ≤ 2 * S.card := by
  rw [second_moment hq]
  simpa [mul_comm] using sum_le_sum (s := S) (fun i _ => energy_le hq i)

lemma fourth_step (hq : ∀ i, IsPMF (q i)) (hi : i ∈ S) :
    avg (pair (tensor q)) (fun z => step i z * jump S z ^ 3) =
      energy q i * (4 + 3 * moment q (S.erase i) 2) := by
  let F := fun z => step i z * jump S z ^ 3
  have he (z : Samples n) : F z + F (exchange {i} z) =
      8 * step i z ^ 2 + 6 * (step i z ^ 2 * jump (S.erase i) z ^ 2) := by
    simp only [F, neg_step, jump_erase hi, jump_same (notMem_erase i S)]
    linarith only [step_four i z]
  have h := avg_congr (pair (tensor q)) he
  have hd : Disjoint ({i} : Finset (Fin n)) (S.erase i) := by simp
  rw [avg_plus, avg_exchange, avg_plus, avg_scale, avg_scale] at h
  unfold step at h
  rw [independent hq hd ((sees_jump {i}).power 2) ((sees_jump _).power 2)] at h
  change avg (pair (tensor q)) F + avg (pair (tensor q)) F =
    8 * avg (pair (tensor q)) (fun z => step i z ^ 2) +
    6 * (avg (pair (tensor q)) (fun z => step i z ^ 2) * moment q (S.erase i) 2) at h
  rw [step_second hq] at h
  change avg (pair (tensor q)) F = _
  linarith only [h]

lemma fourth_le (hq : ∀ i, IsPMF (q i)) (S : Finset (Fin n)) :
    moment q S 4 ≤ (6 * (S.card:ℝ) - 2) * moment q S 2 := by
  have he (z : Samples n) : jump S z ^ 4 = jump S z * jump S z ^ 3 := by ring
  rw [second_moment hq, moment]
  simp_rw [he]
  rw [split_jump, mul_sum]
  apply sum_le_sum
  intro i hi
  rw [fourth_step hq hi, mul_comm (energy q i)]
  apply mul_le_mul_of_nonneg_right _ (energy_nn hq i)
  have hh : (S.erase i).card + 1 = S.card := card_erase_add_one hi
  have hc : ((S.erase i).card : ℝ) + 1 = S.card := by exact_mod_cast hh
  linarith only [hc, second_le hq (S.erase i)]

end
end Solution.Signals
