import Solution.Arms.Cost
import Solution.Arms.Flags

/-!
# The part of a block outside the cell containing zero

For a given block, single out the words that hit that block and
lie outside the origin cell. On every other cell, membership is
determined by either of the two block indicators. For the deletion
of this block, the cost of the whole code on the selected part
comes on top of the cost of recognizing the origin cell.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section


variable {n m : ℕ} (L : Layout n m)
variable {β : Type} [DecidableEq β] (g : Cube n → β)

def removed (b : Bool) (x : Cube n) := separate g x && mark L b x

def rest (b : Bool) := cut (law L) (removed L g b) true

lemma rest_nn (b : Bool) : IsFinMeas (rest L g b) := cut_meas (law_pmf L) _ _

lemma rest_eq (b : Bool) :
    rest L g b =
      cut (law L) (fun x => (separate g x,survivorBlockView (L.block b) x)) (true,0) := by
  funext x
  by_cases hx : law L x = 0
  · simp [rest,cut,hx]
  by_cases h : g x = g 0
  · simp [rest,removed,cut,separate,h]
  have ht : mark L b x = true ↔ mark L (!b) x = false := by
    constructor
    · intro he
      exact (one_side L hx b).resolve_left (by simp [he])
    intro he
    by_contra! hn
    have he' := (neither L x hx b).mp ⟨by simpa using hn,he⟩
    exact h (congrArg g he')
  simp [rest,removed,cut,separate,h,dark L x hx b,ht]

variable [Fintype β]

lemma recover_rest (b : Bool) :
    Hvar g (rest L g b) + mix (a-amount L g b) (q+amount L g b) ≤
      condH g (survivorBlockView (L.block b)) (law L) := by
  have hp := law_pmf L
  let W := survivorBlockView (L.block b) (alpha := Bit)
  have he := condH_eq_of_mutual_recode_left hp g (fun x => (g x,separate g x)) W
    (fun c => (c,decide (c ≠ g 0))) Prod.fst (fun _ => rfl) (fun _ => rfl)
  rw [← he,Rounding.chain hp,rest_eq]
  apply add_le_add (cut_le hp g (fun x => (separate g x,W x)) (true,0))
  apply le_trans _ (cut_le hp (separate g) W 0)
  have ha : IsFinMeas (ambiguity L g b) := isFinMeas_push (cut_meas hp W 0)
  change _ ≤ H (ambiguity L g b)
  rw [two_entropy ha,cell_ambiguity,
    show ambiguity L g b true = a - amount L g b by
      linarith only [total_ambiguity L g b,cell_ambiguity L g b],add_comm q]

omit [Fintype β] in
lemma other_cell (b : Bool) {c : β} (hc : c ≠ g 0) :
    MI (mark L b) (mark L (!b)) (cut (law L) g c) =
      H (push (removed L g b) (cut (law L) g c)) := by
  let p := cut (law L) g c
  let U := mark L b
  let V := mark L (!b)
  have hp : IsFinMeas p := cut_meas (law_pmf L) _ _
  have ht (x) (hx : p x ≠ 0) : g x = c ∧ law L x ≠ 0 := by
    unfold p cut at hx
    split at hx
    · exact ⟨by assumption,hx⟩
    contradiction
  have h₀ : table U V p false false = 0 := by
    apply sum_eq_zero
    intro x hx
    by_contra hn
    have hh := (neither L x (ht x hn).2 b).mp (Prod.mk.inj (mem_filter.mp hx).2)
    exact hc ((ht x hn).1.symm.trans (congrArg g hh))
  have h₁ : table U V p true true = 0 := by
    apply sum_eq_zero
    intro x hx
    by_contra hn
    obtain ⟨hu,hv⟩ : mark L b x = true ∧ mark L (!b) x = true :=
      Prod.mk.inj (mem_filter.mp hx).2
    simpa [hu,hv] using one_side L (ht x hn).2 b
  have hr : push (removed L g b) p = push U p := by
    funext i
    rw [push,push,sum_filter,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases he : p x = 0
    · simp [he]
    simp [removed,separate,(ht x he).1,hc,U]
  change MI U V p = H (push (removed L g b) p)
  rw [hr,pair_entropy hp U V 0 _ _ h₀ rfl rfl h₁,
    two_entropy (isFinMeas_push hp),fst_sum U V p true,fst_sum U V p false,h₀,h₁,
    zero_add,zero_add,add_zero,mix_symm _ 0,mix_zero,sub_zero]
  rfl

lemma mark_budget (b : Bool) :
    condH (removed L g b) g (law L) +
      (mix (amount L g b) (q+amount L g (!b)) - mix (amount L g b) q) =
      condMI (mark L b) (mark L (!b)) g (law L) := by
  have hh : push (removed L g b) (originCell L g) true = 0 := by
    apply sum_eq_zero
    intro x hx
    have h : g x ≠ g 0 := by
      simpa [separate] using (Bool.and_eq_true _ _ |>.mp (mem_filter.mp hx).2).1
    simp [originCell,cut,h]
  have h₀ : H (push (removed L g b) (originCell L g)) = 0 := by
    rw [two_entropy (isFinMeas_push (cell_nn L g)),hh,mix_zero]
  have h₁ := pair_entropy (cell_nn L g) (mark L b) (mark L (!b)) _ _ _ (empty_marks L g b)
    (first_mark L g b) (second_mark L g b) (full_marks L g b)
  rw [cond_cut (law_pmf L),condMI_eq_sum_MI_fibers (law_pmf L),← eq_sub_iff_add_eq',
    ← sum_sub_distrib,sum_eq_single (g 0)]
  · exact (congrArg (· - H (push (removed L g b) (originCell L g))) h₁).trans
      (by rw [h₀,sub_zero]) |>.symm
  · intro c _ hc
    exact sub_eq_zero.mpr (other_cell L g b hc)
  · simp
end
end Solution.Arms
