import Solution.Certificate.Source

/-!
# Entropy bounds in common units

All costs and prices are natural numbers in units of one bit
divided by the denominator and by a fixed binary scale.
-/

namespace Solution.Certificate
open stoch_to_det FiniteInfo Finset Real
noncomputable section

open Signals
variable {n m k e : ℕ} {T : Table n m k e}

def scale : ℕ := 2^24
def factor (w : Fin k → ℕ) : ℝ := (den w : ℝ) * scale
def full : Fin k → Bool := fun _ => true

/-- Reduce the argument to a numeral before starting repeated squaring.
This lets different cells share the calculation at the same integer mass. -/
def atMass (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | t+1 => f (t+1)

lemma atMass_eq (f : ℕ → ℕ) : atMass f = f := by
  funext t
  cases t <;> rfl

def low {α : Type} [DecidableEq α] (w : Fin k → ℕ) (s : Fin k → Bool) (f : Fin k → α) :=
  charge w s f (atMass (lower 24 (den w)))

def high {α : Type} [DecidableEq α] (w : Fin k → ℕ) (s : Fin k → Bool) (f : Fin k → α) :=
  charge w s f (atMass (upper 24 (den w)))

lemma range_cell {α : Type} [DecidableEq α] {w : Fin k → ℕ} (hw : 0 < den w)
    (s : Fin k → Bool) (f : Fin k → α) :
    (low w s f : ℝ) ≤ factor w * cell (pm w) s f ∧
      factor w * cell (pm w) s f ≤ high w s f := by
  rw [low,high,atMass_eq,atMass_eq]
  exact estimate hw rfl (log_bounds hw 24) s f

lemma range_observable {α : Type} [Fintype α] [DecidableEq α]
    {w : Fin k → ℕ} (hw : 0 < den w) (f : Fin k → α) :
    (low w full f : ℝ) ≤ factor w * Hvar f (pm w) ∧
      factor w * Hvar f (pm w) ≤ high w full f := by
  rw [← cell_all (normalized hw)]
  exact range_cell hw _ _

lemma factor_pos {w : Fin k → ℕ} (hw : 0 < den w) : 0 < factor w := by
  unfold factor scale
  positivity

variable (h : Valid T) {w : Fin k → ℕ} (hw : 0 < den w)

include h hw in
lemma range_word : (low w full id : ℝ) ≤ factor w * H (T.source w) ∧
    factor w * H (T.source w) ≤ high w full id := by
  have hinj : Function.Injective T.word := fun i j he => h.unique i j (congrFun he)
  have he := cell_recode (pm w) full T.word id (fun i j => hinj.eq_iff)
  change (low w full id : ℝ) ≤ factor w * Hvar T.word (pm w) ∧
    factor w * Hvar T.word (pm w) ≤ high w full id
  unfold full at he
  rw [← cell_all (normalized hw),he]
  exact range_cell hw _ _

include hw in
lemma range_column (T : Table n m k e) (a : Fin n) :
    factor w * H (marg (T.source w) a) ≤ high w full (fun j => T.word j a) := by
  rw [marg,Table.source,push_push]
  exact (range_observable hw (fun j => T.word j a)).2

include h hw in
lemma range_view (r : Fin e) :
    let v := Hvar (survivorBlockView (h.deletion r)) (T.source w)
    (low w full (T.obs r) : ℝ) ≤ factor w * v ∧ factor w * v ≤ high w full (T.obs r) := by
  have he := cell_recode (pm w) full (T.obs r)
    (survivorBlockView (h.deletion r) ∘ T.word) (h.classes r)
  unfold full at he
  rw [Table.source,Hvar_push_source,← cell_all (normalized hw),← he]
  exact range_cell hw _ _

end
end Solution.Certificate
