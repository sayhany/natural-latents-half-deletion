import Solution.Certificate.Bounds

/-!
# Paying for a cell of any deterministic code

Choose a deletion by looking at the cell containing the distinguished
atom. The same prices must work for every cell missing this atom.
Thus checking subsets is enough even when the code alphabet is large.
-/

namespace Solution.Certificate
open stoch_to_det FiniteInfo Finset Real
noncomputable section

open Signals
variable {n m k e : ℕ} {T : Table n m k e}

def award (a : Fin k → ℕ) (s : Fin k → Bool) :=
  total k (fun i => if s i then a i else 0)

def income (T : Table n m k e) (s : Fin k → Bool) :=
  total n (fun a => low T.weights s (fun i => T.word i a)) +
    low T.weights s (fun _ => ())

abbrev pays (T : Table n m k e) (s : Fin k → Bool) (r : Fin e) :=
  award (T.price r) s + n * high T.weights s (fun _ => ()) ≤
    income T s + low T.weights s (T.obs r)

abbrev enough (T : Table n m k e) (r : Fin e) :=
  T.floor + high T.weights full id + high T.weights full (T.obs r) ≤ total k (T.price r)

abbrev checks (T : Table n m k e) (s : Fin k → Bool) :=
  if s T.pivot then ∃ r, pays T s r ∧ enough T r else ∀ r, pays T s r

def value (T : Table n m k e) (r : Fin e) (s : Fin k → Bool) :=
  let q := pm T.weights
  (∑ a, cell q s (fun j => T.word j a)) + cell q s (T.obs r) -
    ((n:ℝ)-1) * cell q s (fun _ => ())

lemma cell_bound (h : Valid T) (s : Fin k → Bool) (r : Fin e) (hs : pays T s r) :
    (∑ i, if s i then (T.price r i : ℝ) else 0) ≤ factor T.weights * value T r s := by
  have h₁ := sum_le_sum (s := univ) fun a _ =>
    (range_cell h.positive s (fun i => T.word i a)).1
  rw [← mul_sum] at h₁
  have h₂ := range_cell h.positive s (T.obs r)
  have h₃ := range_cell h.positive s (fun _ => ())
  have hc := mul_le_mul_of_nonneg_left h₃.2 (Nat.cast_nonneg (α := ℝ) n)
  unfold pays award income at hs
  have ha := Nat.cast_le (α := ℝ) |>.mpr hs
  simp only [total_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] at ha
  unfold value
  dsimp only
  linarith only [ha,h₁,h₂.1,h₃.1,hc]

lemma choose_row {β : Type} [DecidableEq β] (hc : ∀ s, checks T s)
    (g : Fin k → β) : ∃ r, enough T r ∧ ∀ z, pays T (fiber g z) r := by
  have hp := hc (fiber g (g T.pivot))
  rw [checks,if_pos (by simp [fiber])] at hp
  obtain ⟨r,hr,he⟩ := hp
  refine ⟨r,he,fun z => ?_⟩
  by_cases hz : g T.pivot = z
  · exact hz ▸ hr
  have ha := hc (fiber g z)
  rw [checks,if_neg (by simp [fiber,hz])] at ha
  exact ha r

lemma floor_bound (h : Valid T) (r : Fin e) (hr : enough T r) :
    (T.floor : ℝ) + factor T.weights * (H T.law +
      Hvar (survivorBlockView (h.deletion r)) T.law) ≤ ∑ i, (T.price r i : ℝ) := by
  have hp := (range_word h h.positive).2
  have hm := (range_view h h.positive r).2
  unfold enough at hr
  have ha := Nat.cast_le (α := ℝ) |>.mpr hr
  simp only [total_eq,Nat.cast_add,Nat.cast_sum] at ha
  unfold Table.law
  linarith only [ha,hp,hm]

end
end Solution.Certificate
