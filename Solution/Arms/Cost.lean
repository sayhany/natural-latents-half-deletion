import Solution.Arms.Counts

/-!
# The deletion chosen by the hard lower bound

Delete the arm that leaves less mass in the cell containing zero.
On an all-zero survivor, even the Boolean question of membership
in this cell costs a specified binary entropy.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

variable {n m : ℕ} (L : Layout n m)
variable {β : Type} [Fintype β] [DecidableEq β] (g : Cube n → β)

def separate (x : Cube n) := decide (g x ≠ g 0)

def ambiguity (b : Bool) :=
  push (separate g) (cut (law L) (survivorBlockView (L.block b)) 0)

omit [Fintype β] in
lemma total_ambiguity (b : Bool) :
    ambiguity L g b true + ambiguity L g b false = q+a := by
  rw [← Fintype.sum_bool]
  change mass (push (separate g) _) = _
  rw [mass_push,← arm_zero L (!b),push,sum_filter,mass]
  apply sum_congr rfl
  intro x _
  by_cases hx : law L x = 0
  · simp [cut,hx]
  simp [cut,dark L x hx b]

omit [Fintype β] in
lemma cell_ambiguity (b : Bool) : ambiguity L g b false = amount L g b + q := by
  have h : push (mark L (!b)) (originCell L g) false = amount L g b + q := by
    have ht : push Prod.snd (both L g b) false =
        push (mark L (!b)) (originCell L g) false := by
      rw [both,push_push]; rfl
    rw [← ht,push,sum_filter,Fintype.sum_prod_type]
    simp [first_mark,empty_marks]
  rw [← h,ambiguity,push,push,sum_filter,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : law L x = 0
  · simp [cut,originCell,hx]
  simp only [separate,decide_eq_false_iff_not,not_not,cut,originCell,dark L x hx b]
  split_ifs <;> rfl

lemma recognition (b : Bool) :
    mix (a-amount L g b) (q+amount L g b) ≤
      condH g (survivorBlockView (L.block b)) (law L) := by
  have hp := law_pmf L
  let D := survivorBlockView (L.block b) (alpha := Bit)
  apply le_trans _ (project hp g D (fun z => decide (z ≠ g 0)))
  apply le_trans _ (cut_le hp (separate g) D 0)
  have ha : IsFinMeas (ambiguity L g b) := isFinMeas_push (cut_meas hp D 0)
  change _ ≤ H (ambiguity L g b)
  rw [two_entropy ha,cell_ambiguity,
    show ambiguity L g b true = a - amount L g b by
      linarith only [total_ambiguity L g b,cell_ambiguity L g b],add_comm q]

end
end Solution.Arms
