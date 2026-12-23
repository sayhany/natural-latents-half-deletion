import Solution.Arms.Remainder
import Solution.Arms.Transfer

/-!
# Accounting for the removed mass

The dependence of the two hit indicators on removed words is paid
for by the code and the conditional total correlation. Keep the
information across blocks in the origin cell as a separate term.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section


variable {n m : ℕ} (L : Layout n m)
variable {β : Type} [DecidableEq β] (g : Cube n → β)

lemma rest_mass (b : Bool) : mass (rest L g b) = a-amount L g b := by
  rw [eq_sub_iff_add_eq,← arm_size L b,amount,push,push,sum_filter,sum_filter,mass,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hc : g x = g 0 <;> cases h : mark L b x <;>
    simp [rest,removed,cut,originCell,separate,hc,h]

lemma rest_empty {b : Bool} {T : Finset (Fin n)} (ht : T ⊆ (L.block b).1) :
    table (hit T) (hit ((L.block b).1 \ T)) (rest L g b) false false = 0 := by
  rw [hit_empty L ht]
  apply sum_eq_zero
  intro x hx
  simp [rest,cut,removed,(show mark L b x = false from (mem_filter.mp hx).2)]

lemma rest_cap {b : Bool} {T : Finset (Fin n)} (ht : T ⊆ (L.block b).1) :
    let U := (L.block b).1 \ T
    let H := table (hit T) (hit U) (rest L g b)
    let u := L.t^T.card
    let v := L.t^U.card
    H true false ≤ edgeCap v ∧ H false true ≤ edgeCap u ∧ H true true ≤ jointHit u v := by
  let U := (L.block b).1 \ T
  have hh (i j) : table (hit T) (hit U) (rest L g b) i j ≤
      table (hit T) (hit U) (law L) i j := by
    apply sum_le_sum
    intro x _
    unfold rest cut
    split
    · exact le_rfl
    exact (law_pmf L).nonneg x
  have ha := fst_sum (hit T) (hit U) (law L) false
  have hb := snd_sum (hit T) (hit U) (law L) false
  have hc := fst_sum (hit T) (hit U) (law L) true
  rw [hit_zero L ht,hit_empty L ht,arm_zero] at ha
  rw [hit_zero L (b := b) (show U ⊆ (L.block b).1 from sdiff_subset),
    hit_empty L ht,arm_zero] at hb
  rw [hit_one L ht] at hc
  have he : L.t^T.card*L.t^U.card = base := by
    rw [← pow_add,show U.card = (L.block b).1.card - T.card from card_sdiff_of_subset ht,
      Nat.add_sub_of_le (card_le_card ht),(L.block b).property,L.pow]
  refine ⟨(hh true false).trans ?_,(hh false true).trans ?_,(hh true true).trans ?_⟩
  · linarith only [hb,edge_eq (L.t^U.card)]
  · linarith only [ha,edge_eq (L.t^T.card)]
  linarith only [hc,hb,margin_id he,edge_eq (L.t^U.card)]

variable [Fintype β] [Nonempty (DeletionSet n m)]

theorem transfer_removed (b : Bool) {T : Finset (Fin n)} (ht : T ⊆ (L.block b).1) :
    MI (hit T) (hit ((L.block b).1 \ T)) (rest L g b) +
      (mix (amount L g b) (q+amount L g (!b)) - mix (amount L g b) q) +
      mix (a-amount L g b) (q+amount L g b) ≤ deletionMaxHardScore (m := m) (law L) g := by
  have h := part_transfer (law_pmf L) (hit T) (hit ((L.block b).1 \ T)) g (removed L g b)
  have ht' := three_charges g L b ht (empty_subset _)
  have hn : 0 ≤ insideCost L g (!b) ∅ := condMI_nonneg (law_pmf L) _ _ _
  have hr := (recover_rest L g b).trans (le_sup'
    (fun D : DeletionSet n m => condH g (survivorBlockView D) (law L)) (mem_univ (L.block b)))
  unfold deletionMaxHardScore
  unfold insideCost at ht' hn
  unfold rest
  unfold rest at hr
  linarith only [h,ht',hn,hr,mark_budget L g b]
end
end Solution.Arms
