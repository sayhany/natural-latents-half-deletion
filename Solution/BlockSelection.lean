import Solution.Rounding.Entropy

/-!
# Selecting the surviving coordinates

For arbitrary real weights hᵢ, put F(S) = ∑ᵢ∈S hᵢ − H(X_S | C).
The sum of the drops F(S) − F(S ∖ {i}) over i ∈ S is at least F(S),
by nonnegativity of conditional dual total correlation on the masked word.
Repeatedly taking a largest drop gives a survivor set of the prescribed
size with at most the original cost per coordinate.
-/

namespace Solution.Blocks
open stoch_to_det FiniteInfo Finset
noncomputable section

variable {n m : ℕ}

lemma select (F : Finset (Fin n) → ℝ)
    (h : ∀ S, F S ≤ ∑ i ∈ S, (F S - F (S.erase i))) (hm : m ≤ n) :
    ∃ S : Finset (Fin n), S.card = n - m ∧ (n : ℝ) * F S ≤ S.card * F univ := by
  induction m with
  | zero => exact ⟨univ, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨S, hS, hF⟩ := ih (by omega)
    have hs : 1 ≤ S.card := by omega
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun j => F S - F (S.erase j))
      (card_pos.mp hs)
    have hstep : F S ≤ (S.card : ℝ) * (F S - F (S.erase i)) := by
      refine (h S).trans ?_
      simpa only [sum_const, nsmul_eq_mul] using
        (sum_le_sum (s := S) fun j hj => hmax j hj)
    have hs' : (1 : ℝ) ≤ S.card := by exact_mod_cast hs
    refine ⟨S.erase i, by rw [card_erase_of_mem hi]; omega, ?_⟩
    rw [card_erase_of_mem hi, Nat.cast_sub hs, Nat.cast_one]
    apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one hs')
    linarith only [mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr hs')]

variable {Ω α β γ : Type} [Fintype Ω] [DecidableEq Ω]
  [Fintype α] [DecidableEq α] [Inhabited α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] {p : Ω → ℝ}

def budget (p : Ω → ℝ) (X : Ω → Fin n → α) (C : Ω → β) (h : Fin n → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  (∑ i ∈ S, h i) - condH (fun w => maskOn S (X w)) C p

lemma budget_drops (hp : IsPMF p) (X : Ω → Fin n → α) (C : Ω → β) (h : Fin n → ℝ)
    (S : Finset (Fin n)) :
    budget p X C h S ≤ ∑ i ∈ S, (budget p X C h S - budget p X C h (S.erase i)) := by
  let Y := fun w => maskOn S (X w)
  let r := fun i => condH (fun w => Y w i) (fun w => (maskDelete i (Y w), C w)) p
  have hr : ∑ i ∈ S, r i ≤ condH Y C p :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => condH_nonneg hp _ _)).trans
      (sub_nonneg.mp (coordinate_condDTC_nonneg hp Y C))
  have step (i : Fin n) (hi : i ∈ S) :
      budget p X C h S - budget p X C h (S.erase i) = h i - r i := by
    have hmask : (fun w => maskDelete i (Y w)) = fun w => maskOn (S.erase i) (X w) := by
      funext w j
      by_cases he : j = i <;> simp [Y, maskDelete, maskOn, he]
    have hc : condH (fun w => (Y w i, maskDelete i (Y w))) C p = condH Y C p :=
      condH_comp_left_eq_of_injective hp Y C (fun x => (x i, maskDelete i x))
        (coordinate_pair_injective i)
    rw [Rounding.chain hp] at hc
    change r i + condH (fun w => maskDelete i (Y w)) C p = condH Y C p at hc
    rw [hmask] at hc
    unfold budget
    change ((∑ j ∈ S, h j) - condH Y C p) - _ = _
    linarith only [hc, sum_erase_add _ h hi]
  rw [sum_congr rfl step, sum_sub_distrib]
  exact sub_le_sub_left hr _

lemma masked_subadditive (hp : IsPMF p) (X : Ω → Fin n → α) (A : Ω → γ)
    (S : Finset (Fin n)) :
    condH (fun w => maskOn S (X w)) A p ≤ ∑ i ∈ S, condH (fun w => X w i) A p := by
  let Y := fun w => maskOn S (X w)
  apply (sub_nonneg.mp (ReplicaCoordinate.coordinate_condTC_nonneg hp Y A)).trans
  rw [← sum_subset (subset_univ S) (f := fun i => condH (fun w => Y w i) A p)
    (fun i _ hi => condH_function_of_condition_zero hp _ A (fun _ => default)
      (fun w => by simp [Y, maskOn, hi]))]
  exact le_of_eq (sum_congr rfl fun i hi => by simp [Y, maskOn, hi])

/-- Some fixed-size survivor has a small conditional entropy difference.
The two conditioning variables need not be related for this inequality. -/
theorem survivor (hp : IsPMF p) (X : Ω → Fin n → α) (A : Ω → γ) (C : Ω → β)
    (hm : m ≤ n) :
    ∃ D : DeletionSet n m,
      (n : ℝ) * (condH (fun w => survivorBlockView D (X w)) A p -
        condH (fun w => survivorBlockView D (X w)) C p) ≤
      ((n : ℝ) - m) * ((∑ i, condH (fun w => X w i) A p) - condH X C p) := by
  let h := fun i => condH (fun w => X w i) A p
  obtain ⟨S, hS, hF⟩ := select _ (budget_drops hp X C h) hm
  let D : DeletionSet n m := ⟨univ \ S, by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]; omega⟩
  have he : survivorBlockView (alpha := α) D = maskOn S := by
    have he' : (univ \ D.1) = S := by ext; simp [D]
    rw [survivorBlockView, he']
  have hu : (fun w => maskOn univ (X w)) = X := by funext w i; simp [maskOn]
  refine ⟨D, ?_⟩
  rw [he]
  unfold budget at hF
  rw [hu, hS, Nat.cast_sub hm] at hF
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (masked_subadditive hp X A S) _)
    (Nat.cast_nonneg n)).trans hF

end
end Solution.Blocks
