import Solution.Moments.Cells

/-!
# Quantitative separation for the shared sign law

Use n s² = 1/4. The large-n bound gives the quantitative growth rate.
A coarser strictly positive estimate suffices for the remaining sizes.
-/

namespace Solution.Signals
open stoch_to_det Finset Real
noncomputable section

variable {n : ℕ} {s : ℝ}

def tilt (n : ℕ) := √(1 / (4 * (n:ℝ)))

lemma tilt_sq (hn : 2 ≤ n) : n * tilt n ^ 2 = 1 / 4 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [tilt, sq_sqrt (by positivity)]
  field_simp

def target (n : ℕ) : ℝ := if 100 ≤ n then 183 / 100000 else 1 / 3000

lemma target_pos (n : ℕ) : 0 < target n := by unfold target; split <;> norm_num

lemma target_le (n : ℕ) : target n ≤ 183 / 100000 := by unfold target; split <;> norm_num

def testFloor (n : ℕ) : ℝ := if 100 ≤ n then 19 / 20 else 9 / 50

lemma target_lt (n : ℕ) :
    4 * (7/10) * target n < 39/50 * (1/144 * testFloor n) := by
  unfold testFloor target
  split <;> norm_num

lemma halves (hn : 2 ≤ n) :
    ∃ S : Finset (Fin n), S.card ≤ Sᶜ.card ∧ 1 ≤ S.card ∧
      n ≤ 2 * S.card + 1 ∧ (S.card:ℝ) + Sᶜ.card = n := by
  obtain ⟨S, _, hs⟩ := exists_superset_card_eq (s := (∅ : Finset (Fin n))) (n := n / 2)
    (by simp) (by simp; omega)
  refine ⟨S, ?_, by omega, by omega, ?_⟩
  · rw [card_compl, Fintype.card_fin]
    omega
  · exact_mod_cast (by simp : S.card + Sᶜ.card = n)

lemma floor_estimate (hn : 2 ≤ n) {k l d a : ℝ}
    (hk : 1 ≤ k) (hkl : k ≤ l) (hs : (n:ℝ) ≤ 2*k+1) (hc : k+l = n)
    (hd : d ≤ 1/4 + (n:ℝ) * (183 / 100000)) (ha : 4*k*l - 8*l*d ≤ a) :
    testFloor n * (n:ℝ)^2 ≤ 57 / 40 * a - 89 / 200 * (4*k*l) := by
  have hl : 0 ≤ l := by linarith
  have h₁ : (n:ℝ) ^ 2 - 1 ≤ 4*k*l := by
    have he := mul_nonneg (show 0 ≤ 1 - (l-k) by linarith) (show 0 ≤ 1 + (l-k) by linarith)
    linarith only [he, congrArg (fun z => z ^ 2) hc]
  unfold testFloor
  split
  · rename_i hn'
    have h₀ : (100:ℝ) ≤ n := by exact_mod_cast hn'
    have hb : 2*d ≤ 18/1000*k := by linarith
    have ht : (10000:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hb hl, ha, h₁, ht]
  · have h₀ : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hb : 2*d ≤ 512/1000*k := by linarith
    have ht : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hb hl, ha, h₁, ht]

lemma mid_bound (V : NLatent (signal n s)) (hs : n * s ^ 2 = 1 / 4)
    (ht : over V tc ≤ 183 / 100000)
    (hd : over V deficit ≤ 1 / 4 + (n:ℝ) * (183 / 100000)) (i j : Fin n) (hij : i ≠ j) :
    over V (fun r => midMoment (marg r) (remaining i j)) ≤ 89 / 100 * n := by
  let S := remaining i j
  have hc : (S.card:ℝ) + 2 = n := by exact_mod_cast remaining_card hij
  have hu : S.card * s ^ 2 ≤ 1 / 4 := by
    linarith only [hs, mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ n by linarith) (sq_nonneg s)]
  apply (mid_mean V S).trans
  linarith only [hc, hd, Nat.cast_nonneg (α := ℝ) S.card,
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) S.card),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) S.card)]

lemma mean_test_floor (V : NLatent (signal n s)) (hn : 2 ≤ n) (hs : n * s ^ 2 = 1 / 4)
    (ht : over V tc ≤ 183 / 100000)
    (hd : over V deficit ≤ 1 / 4 + (n:ℝ) * (183 / 100000)) :
    ∃ S : Finset (Fin n), 1/144 * testFloor n ≤
      s^4/9 * (margin n s * over V (loadTest S) - 2 * s^2 * over V (loadMid S)) := by
  obtain ⟨S,h₁,h₂,h₃,h₄⟩ := halves hn
  have hw : 0 ≤ over V (loadTest S) :=
    avg_nonneg V.prior_isPMF fun v =>
      avg_nonneg (pair_pmf (tensor_pmf (marg_pmf (V.comp_isPMF v)))) (fun z => by
        unfold weight; positivity)
  have he := floor_estimate hn (by exact_mod_cast h₂ : (1:ℝ) ≤ S.card)
    (by exact_mod_cast h₁) (by exact_mod_cast h₃) h₄ hd (loadTest_mean V h₁)
  have hm := loadMid_mean V S (mid_bound V hs ht hd)
  have hh : 57/40 ≤ margin n s := by unfold margin; linarith only [hs, sq_nonneg s]
  have hleft : 1/144 * testFloor n = s^4/9 * (testFloor n * (n:ℝ)^2) := by
    linear_combination -testFloor n / 9 * congrArg (fun x => x ^ 2) hs
  refine ⟨S, hleft.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  linarith only [he, mul_le_mul_of_nonneg_left hm (sq_nonneg s),
    mul_le_mul_of_nonneg_right hh hw, congrArg (fun t => (S.card:ℝ) * Sᶜ.card * t) hs]

variable [Nonempty (DeletionSet n 1)]

lemma moment_hard_lower (hn : 2 ≤ n) {β : Type} [Fintype β] [DecidableEq β]
    (code : Cube n → β) :
    target n ≤ deletionMaxHardScore (m := 1) (signal n (tilt n)) code := by
  by_contra! h
  have hs := tilt_sq hn
  let s := tilt n
  let V := NLatent.ofFunction (signal_pmf n s) code
  have ht : over V tc ≤ target n := (tc_budget (signal_pmf n s) code).trans h.le
  have hd : over V deficit ≤ 1/4 + (n:ℝ) * (183/100000) := by
    apply (deficit_budget s code).trans
    rw [mul_add, show (n:ℝ)*s^2 = 1/4 from hs]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (h.le.trans (target_le n))
      (Nat.cast_nonneg _)) _
  obtain ⟨S,hh⟩ := mean_test_floor V hn hs (ht.trans (target_le n)) hd
  have he := (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 39/50)).trans
    (test_mean code s S)
  have hu : 4 * log 2 * over V tc ≤ 4 * (7/10) * target n := by
    apply (mul_le_mul_of_nonneg_left ht (by have := log_pos one_lt_two; positivity :
      0 ≤ 4 * log 2)).trans
    exact mul_le_mul_of_nonneg_right (by linarith [log_two_lt_d9]) (target_pos n).le
  exact (target_lt n).not_ge (he.trans hu)

theorem moment_T (hn : 2 ≤ n) :
    target n ≤ deletionMaxT (m := 1) (signal n (tilt n)) := by
  rw [deletionMaxT, dif_pos (signal_pmf _ _)]
  exact le_ciInf (moment_hard_lower hn)

end
end Solution.Signals
