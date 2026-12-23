import Solution.Arms.Counts
import Solution.Arms.Split
import Solution.Arms.Tangent
import Solution.Arms.Interval

/-!
# Two hit indicators in the cell containing zero

On the entire law the chances of silence follow from the product
form of a branch. The restriction to a cell can only decrease the
two off-diagonal entries of the indicator table. Its zero entry is
the origin plus all retained mass of the opposite arm.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section


variable {n m : ℕ} (L : Layout n m)
variable {β : Type} [DecidableEq β] (g : Cube n → β)
variable {b : Bool} {T : Finset (Fin n)}

lemma hit_zero (ht : T ⊆ (L.block b).1) :
    push (hit T) (law L) false = (1 + blank (L.t^T.card))/2 := by
  have hm (c : Bool) :
      push (hit T) (branch L c) false = blank (L.t ^ ((L.block c).1 ∩ T).card) := by
    rw [← view_mass,push,push,sum_filter,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : maskOn T x = 0 <;> simp [hit,h]
  have hh : push (hit T) (law L) false =
      1/2 * push (hit T) (branch L b) false + 1/2 * push (hit T) (branch L (!b)) false := by
    cases b <;> simp [push,law,sum_add_distrib,mul_sum,add_comm]
  rw [hh,hm,hm,inter_eq_right.mpr ht,
    disjoint_iff_inter_eq_empty.mp ((L.disjoint b).symm.mono_right ht),card_empty,pow_zero,blank_one]
  ring

lemma hit_one (ht : T ⊆ (L.block b).1) :
    push (hit T) (law L) true = margin (L.t^T.card) := by
  have h := mass_one (isPMF_push (f := hit T) (law_pmf L))
  rw [Fintype.sum_bool,hit_zero L ht] at h
  unfold margin
  unfold blank at h
  linarith only [h]

lemma hit_empty (ht : T ⊆ (L.block b).1) (p : Cube n → ℝ) :
    table (hit T) (hit ((L.block b).1 \ T)) p false false = push (mark L b) p false := by
  rw [table,push,push,sum_filter,sum_filter]
  apply sum_congr rfl
  intro x _
  have he : ((∀ i ∈ T, x i = 0) ∧ (∀ i ∈ (L.block b).1 \ T, x i = 0)) ↔
      ∀ i ∈ (L.block b).1, x i = 0 := by
    constructor
    · rintro ⟨h₁,h₂⟩ i hi
      by_cases h : i ∈ T
      · exact h₁ i h
      exact h₂ i (mem_sdiff.mpr ⟨hi,h⟩)
    intro h
    exact ⟨fun i hi => h i (ht hi),fun i hi => h i (mem_sdiff.mp hi).1⟩
  simp only [mark,deletedBlockView,hit,Prod.mk.injEq,decide_eq_false_iff_not,not_not,mask_eq,he]
  simp [mask_eq]

lemma hit_cell (ht : T ⊆ (L.block b).1) :
    table (hit T) (hit ((L.block b).1 \ T)) (originCell L g) false false =
      q + amount L g (!b) := by
  have h : push Prod.fst (both L g b) false = push (mark L b) (originCell L g) false := by
    rw [both,push_push]; rfl
  rw [hit_empty L ht,← h,push,sum_filter,Fintype.sum_prod_type]
  simp [second_mark,empty_marks,add_comm]

lemma table_total (f k : Cube n → Bool) (p : Cube n → ℝ) :
    table f k p true true + table f k p true false +
      table f k p false true + table f k p false false = mass p := by
  have h := mass_push f p
  unfold mass at h
  rw [Fintype.sum_bool,fst_sum f k p true,fst_sum f k p false] at h
  exact (add_assoc _ _ _).trans h

lemma hit_union (ht : T ⊆ (L.block b).1) :
    let H := table (hit T) (hit ((L.block b).1 \ T)) (originCell L g)
    H true true + H true false + H false true = amount L g b := by
  let p := originCell L g
  have hh := table_total (hit T) (hit ((L.block b).1 \ T)) p
  rw [hit_empty L ht] at hh
  have ha : mass (push (mark L b) p) = mass p := mass_push _ _
  rw [mass,Fintype.sum_bool] at ha
  apply add_right_cancel (b := push (mark L b) p false)
  exact hh.trans ha.symm

lemma table_le (f k : Cube n → Bool) (i j : Bool) :
    table f k (originCell L g) i j ≤ table f k (law L) i j :=
  sum_le_sum fun x _ => cell_le L g x

lemma hit_caps (ht : T ⊆ (L.block b).1) :
    let U := (L.block b).1 \ T
    let H := table (hit T) (hit U) (originCell L g)
    H true false ≤ edgeCap (L.t^U.card) ∧ H false true ≤ edgeCap (L.t^T.card) ∧
      H true true + H true false ≤ margin (L.t^T.card) := by
  let U := (L.block b).1 \ T
  have hh := table_le L g (hit T) (hit U)
  have ha := fst_sum (hit T) (hit U) (law L) false
  have hb := snd_sum (hit T) (hit U) (law L) false
  have hc := fst_sum (hit T) (hit U) (law L) true
  rw [hit_zero L ht,hit_empty L ht,arm_zero] at ha
  rw [hit_zero L (b := b) (show U ⊆ (L.block b).1 from sdiff_subset),
    hit_empty L ht,arm_zero] at hb
  rw [hit_one L ht] at hc
  refine ⟨(hh true false).trans ?_,(hh false true).trans ?_,?_⟩
  · linarith only [hb,edge_eq (L.t^U.card)]
  · linarith only [ha,edge_eq (L.t^T.card)]
  exact (add_le_add (hh true true) (hh true false)).trans hc.ge

end
end Solution.Arms
