import Solution.Arms.Crossing
import Solution.Arms.Origin

/-!
# Masses in the origin cell

Only three outcomes of the two arm indicators occur. The origin
cannot be divided between cells by a deterministic function.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

variable {n m : ℕ} (L : Layout n m)
variable {β : Type} [DecidableEq β] (g : Cube n → β)

lemma arm_zero (b : Bool) :
    push (mark L b) (law L) false = q+a := by
  have hm (c : Bool) :
      push (mark L b) (branch L c) false = blank (L.t ^ ((L.block c).1 ∩ (L.block b).1).card) := by
    rw [← view_mass]
    rw [push,push,sum_filter,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : maskOn (L.block b).1 x = 0 <;> simp [mark,deletedBlockView,h]
  have hh : push (mark L b) (law L) false =
      1/2 * push (mark L b) (branch L b) false + 1/2 * push (mark L b) (branch L (!b)) false := by
    cases b <;> simp [push,law,sum_add_distrib,mul_sum,add_comm]
  rw [hh,hm,hm,inter_self,(L.block b).property,L.pow,
    disjoint_iff_inter_eq_empty.mp (L.disjoint b).symm,card_empty,pow_zero,zero_price,blank_one]
  linarith only [endpoint]

lemma arm_size (b : Bool) :
    push (mark L b) (law L) true = a := by
  have h := mass_one (isPMF_push (f := mark L b) (law_pmf L))
  rw [Fintype.sum_bool,arm_zero] at h
  linarith only [h,endpoint]

def originCell := cut (law L) g (g 0)

def amount (b : Bool) := push (mark L b) (originCell L g) true

def both (b : Bool) := push (fun x => (mark L b x,mark L (!b) x)) (originCell L g)

lemma cell_nn : IsFinMeas (originCell L g) := cut_meas (law_pmf L) _ _

lemma cell_le (x : Cube n) : originCell L g x ≤ law L x := by
  unfold originCell cut
  split
  · exact le_rfl
  exact (law_pmf L).nonneg x

lemma cell_pos {x : Cube n} (hx : originCell L g x ≠ 0) : law L x ≠ 0 :=
  (((cell_nn L g x).lt_of_ne (Ne.symm hx)).trans_le (cell_le L g x)).ne'

lemma amount_nn (b : Bool) : 0 ≤ amount L g b := isFinMeas_push (cell_nn L g) _

lemma amount_le (b : Bool) : amount L g b ≤ a := by
  rw [← arm_size L b,amount,push,push]
  exact sum_le_sum fun i _ => cell_le L g i

lemma empty_marks (b : Bool) : both L g b (false,false) = q := by
  rw [both,push,sum_eq_single (0 : Cube n)]
  · simp [originCell,cut,law_zero]
  · intro x hx hn
    have ht := (mem_filter.mp hx).2
    by_contra hz
    exact hn ((neither L x (cell_pos L g hz) b).mp (Prod.mk.inj ht))
  · simp [mark,deletedBlockView,zero_mask]

lemma full_marks (b : Bool) : both L g b (true,true) = 0 := by
  apply sum_eq_zero
  intro x hx
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (mem_filter.mp hx).2
  by_contra hz
  have h := one_side L (cell_pos L g hz) b
  simp only [h₁,h₂] at h
  simp at h

lemma first_mark (b : Bool) : both L g b (true,false) = amount L g b := by
  have h : push Prod.fst (both L g b) true = amount L g b := by
    rw [both,push_push]; rfl
  rw [push,sum_filter,Fintype.sum_prod_type] at h
  simpa [full_marks] using h

lemma second_mark (b : Bool) : both L g b (false,true) = amount L g (!b) := by
  rw [← first_mark]
  simp only [both,push,Prod.mk.injEq,Bool.not_not,and_comm]

lemma cell_information [Fintype β] (b : Bool) :
    mix (amount L g b) (q + amount L g (!b)) - mix (amount L g b) q ≤
      condMI (mark L b) (mark L (!b)) g (law L) := by
  have he := pair_entropy (cell_nn L g) (mark L b) (mark L (!b)) _ _ _ (empty_marks L g b)
    (first_mark L g b) (second_mark L g b) (full_marks L g b)
  rw [← he,condMI_eq_sum_MI_fibers (law_pmf L)]
  exact single_le_sum (fun z _ => MI_nonneg_of_isFinMeas (cut_meas (law_pmf L) g z) _ _)
    (mem_univ (g 0))

end
end Solution.Arms
