import Solution.Moments.Jumps

/-!
# Weighted midpoint moments

After the two odd parts have canceled, a term selects one differing
coordinate in each block. These two coordinates make no contribution to
the midpoint. The remaining midpoint is independent of both selections.
-/

namespace Solution.Signals
open stoch_to_det Finset Real
noncomputable section

variable {n : ℕ} {q : Fin n → Bit → ℝ} {S : Finset (Fin n)} {i j : Fin n}

def remaining (i j : Fin n) := (univ.erase i).erase j

lemma remaining_card (hij : i ≠ j) : (remaining i j).card + 2 = n := by
  have h₁ := card_erase_add_one (mem_univ i)
  have h₂ := card_erase_add_one (show j ∈ univ.erase i by simp [Ne.symm hij])
  rw [card_univ, Fintype.card_fin] at h₁
  unfold remaining
  omega

lemma mid_exchange (i : Fin n) (z : Samples n) :
    mid univ (exchange {i} z) = mid univ z := by
  have he (x : Cube n) : block univ x = block {i} x + block {i}ᶜ x := (block_sum {i} x).symm
  obtain ⟨h₁,h₂,h₃,h₄⟩ := block_exchange {i} z
  simp only [mid, he, h₁, h₂, h₃, h₄]
  ring

lemma mid_erase (hi : i ∈ S) {z : Samples n} (h : step i z ≠ 0) :
    mid S z = mid (S.erase i) z := by
  have h₀ (a b : Bit) (he : spin a - spin b ≠ 0) : spin a + spin b = 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [spin] at *
  have he (x : Cube n) : block S x = spin (x i) + block (S.erase i) x :=
    (add_sum_erase S (fun j => spin (x j)) hi).symm
  rw [step_eq] at h
  rw [mid, mid, he, he]
  linarith only [h₀ _ _ h]

lemma sees_steps (i j : Fin n) :
    Sees {i,j} (fun z => step i z ^ 2 * step j z ^ 2) := by
  intro z w h₁ h₂
  simp only [step_eq, h₁ i (by simp), h₂ i (by simp), h₁ j (by simp), h₂ j (by simp)]

lemma avg_steps (hq : ∀ i, IsPMF (q i)) (hij : i ≠ j) :
    avg (pair (tensor q)) (fun z => step i z ^ 2 * step j z ^ 2) = energy q i * energy q j := by
  have hd : Disjoint ({i}:Finset (Fin n)) {j} := by simp [hij]
  rw [← step_second hq, ← step_second hq]
  exact independent hq hd ((sees_jump _).power 2) ((sees_jump _).power 2)

def midMoment (q : Fin n → Bit → ℝ) (S : Finset (Fin n)) :=
  avg (pair (tensor q)) (fun z => mid S z ^ 2)

lemma step_mid (hq : ∀ i, IsPMF (q i)) (hij : i ≠ j) :
    avg (pair (tensor q)) (fun z => step j z ^ 2 * (step i z ^ 2 * mid univ z ^ 2)) =
      energy q i * energy q j * midMoment q (remaining i j) := by
  have he (z : Samples n) : step j z ^ 2 * (step i z ^ 2 * mid univ z ^ 2) =
      (step i z ^ 2 * step j z ^ 2) * mid (remaining i j) z ^ 2 := by
    by_cases hi : step i z = 0
    · simp [hi]
    by_cases hj : step j z = 0
    · simp [hj]
    rw [mid_erase (mem_univ i) hi, mid_erase (show j ∈ univ.erase i by simp [Ne.symm hij]) hj]
    unfold remaining
    ring
  have hd : Disjoint ({i,j} : Finset (Fin n)) (remaining i j) := by simp [remaining]
  simp_rw [he]
  rw [independent hq hd (sees_steps i j) ((sees_mid _).power 2), avg_steps hq hij]
  rfl

lemma mixed_mid (hq : ∀ i, IsPMF (q i)) (S : Finset (Fin n)) :
    avg (pair (tensor q)) (fun z => weight S z * mid univ z ^ 2) =
    ∑ i ∈ S, ∑ j ∈ Sᶜ, energy q i * energy q j * midMoment q (remaining i j) := by
  have hh (i) (hi : i ∈ S) (z : Samples n) :
      jump Sᶜ (exchange {i} z) ^ 2 * mid univ (exchange {i} z) ^ 2 =
        jump Sᶜ z ^ 2 * mid univ z ^ 2 := by
    rw [jump_same (by simpa : i ∉ Sᶜ), mid_exchange]
  simp only [weight, mul_assoc]
  rw [weighted_second q S (fun z => jump Sᶜ z ^ 2 * mid univ z ^ 2) hh]
  apply sum_congr rfl
  intro i hi
  have hd (j) (hj : j ∈ Sᶜ) : i ≠ j := by rintro rfl; simp [hi] at hj
  have hm (j) (hj : j ∈ Sᶜ) (z : Samples n) :
      step i (exchange {j} z) ^ 2 * mid univ (exchange {j} z) ^ 2 =
        step i z ^ 2 * mid univ z ^ 2 := by
    rw [mid_exchange, step_eq, step_eq]
    simp [exchange, hd j hj]
  have he (z : Samples n) : step i z ^ 2 * (jump Sᶜ z ^ 2 * mid univ z ^ 2) =
      jump Sᶜ z ^ 2 * (step i z ^ 2 * mid univ z ^ 2) := by ring
  simp_rw [he]
  rw [weighted_second q Sᶜ (fun z => step i z ^ 2 * mid univ z ^ 2) hm]
  exact sum_congr rfl fun j hj => (step_mid hq (hd j hj)).trans (mul_assoc _ _ _)

lemma weight_mean (hq : ∀ i, IsPMF (q i)) (S : Finset (Fin n)) :
    avg (pair (tensor q)) (weight S) = moment q S 2 * moment q Sᶜ 2 :=
  independent hq disjoint_compl_right ((sees_jump S).power 2) ((sees_jump Sᶜ).power 2)

lemma weight_fourth (hq : ∀ i, IsPMF (q i)) (S : Finset (Fin n)) :
    avg (pair (tensor q)) (fun z => weight S z * decay S z) ≤
      (6 * (n:ℝ) - 4)/4 * avg (pair (tensor q)) (weight S) +
      2 * avg (pair (tensor q)) (fun z => weight S z * mid univ z ^ 2) := by
  have he (z : Samples n) : weight S z * decay S z =
      1/4 * (jump S z ^ 4 * jump Sᶜ z ^ 2 + jump S z ^ 2 * jump Sᶜ z ^ 4) +
      2 * (weight S z * mid univ z ^ 2) := by unfold decay weight; ring
  have hw (k l : ℕ) : avg (pair (tensor q)) (fun z => jump S z ^ k * jump Sᶜ z ^ l) =
      moment q S k * moment q Sᶜ l :=
    independent hq disjoint_compl_right ((sees_jump S).power k) ((sees_jump Sᶜ).power l)
  have hn (T : Finset (Fin n)) : 0 ≤ moment q T 2 :=
    avg_nonneg (pair_pmf (tensor_pmf hq)) fun _ => sq_nonneg _
  have hc : (S.card:ℝ) + Sᶜ.card = n := by exact_mod_cast (by simp : S.card + Sᶜ.card = n)
  simp_rw [he]
  rw [avg_plus, avg_scale, avg_scale, avg_plus, hw, hw, weight_mean hq]
  apply add_le_add_left
  linarith only [mul_le_mul_of_nonneg_right (fourth_le hq S) (hn Sᶜ),
    mul_le_mul_of_nonneg_left (fourth_le hq Sᶜ) (hn S),
    congrArg (fun x => x * moment q S 2 * moment q Sᶜ 2) hc]

end
end Solution.Signals
