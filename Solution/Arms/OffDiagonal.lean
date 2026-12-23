import Solution.Arms.Outside
import Solution.Arms.Corner

/-!
# Dependence in the discarded part of a block

All the nonzero patterns together have mass a. Retaining x
in the origin cell can reduce the product of the off-diagonal
entries by at most x times the larger of their two original masses.
Use the same joint hit probability in the numerator and denominator
of the bound for the table with an empty corner.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section


def edgeMax (m : ℕ) := edgeCap (splitLimit m)

lemma lost_product {m : ℕ} {x u v J A B : ℝ}
    (he : u*v = base) (hr : u ≤ splitLimit m) (hv : v ≤ u)
    (h₀ : J+A+B = a-x) (h₁ : A ≤ edgeCap v) (h₂ : B ≤ edgeCap u)
    (h₃ : J ≤ jointHit u v) :
    jointHit u v*(retain*base/2) - edgeMax m*x ≤ A*B := by
  have hb : edgeCap u ≤ edgeMax m := by unfold edgeMax edgeCap retain; linarith only [hr]
  have ha' : A ≤ edgeMax m := by
    unfold edgeMax edgeCap retain at *
    linarith only [h₁,hv,hr]
  have hh : edgeCap v - A + (edgeCap u - B) ≤ x := by
    linarith only [h₀,h₃,mass_id he]
  have hn : 0 ≤ edgeMax m := by unfold edgeMax edgeCap splitLimit; split <;> norm_num [retain,base]
  rw [edge_product he]
  linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr h₂),mul_le_mul_of_nonneg_left hh hn]

lemma outer_ratio {m : ℕ} {x t : ℝ} (hx : 0 ≤ x) (hf : jointFloor m ≤ t) :
    0.69315 * outer m x * (t+a) ≤ 2*(t*(retain*base/2) - edgeMax m*x) := by
  have hh := mul_nonneg hx (sub_nonneg.mpr hf)
  by_cases h : m = 3 <;>
    simp only [outer,edgeMax,edgeCap,splitLimit,jointFloor,h,if_false,if_true,retain,base,a] at * <;>
    linarith only [hf,hh,hx]

lemma empty_corner_bound {m : ℕ} {x J A B I t : ℝ} (hx : 0 ≤ x) (ha : x ≤ 0.075)
    (hh : J+A+B = a-x) (hj : 0 ≤ J) (hJ : J ≤ t) (hf : jointFloor m ≤ t)
    (ht : t*(retain*base/2) - edgeMax m*x ≤ A*B)
    (hi : 2*A*B/(2*J+A+B) ≤ log 2 * I) (hn : 0 ≤ I) :
    outer m x ≤ I := by
  have hp : 0 < 2*J+A+B := by
    unfold a at hh
    linarith only [hh,ha,hj]
  have hu : 2*J+A+B ≤ t+a := by linarith only [hh,hJ,hx]
  rw [div_le_iff₀ hp] at hi
  have h₀ := mul_le_mul_of_nonneg_right (show log 2 ≤ 0.69315 by linarith only [log_two_lt_d9]) hn
  apply le_of_mul_le_mul_right _ (hp.trans_le hu)
  linarith only [ht,hi,outer_ratio hx hf,mul_le_mul h₀ hu hp.le (by positivity : 0 ≤ 0.69315*I)]

variable {n m : ℕ} (L : Layout n m)
variable {β : Type} [DecidableEq β] (g : Cube n → β)

lemma outside_bound (b : Bool) (hm : 2 ≤ m) (ha : amount L g b ≤ 0.075) :
    ∃ T ⊆ (L.block b).1, outer m (amount L g b) ≤
      MI (hit T) (hit ((L.block b).1 \ T)) (rest L g b) := by
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (s := (L.block b).1) (n := m/2)
    (by rw [(L.block b).property]; omega)
  refine ⟨T,ht,?_⟩
  let U := (L.block b).1 \ T
  let u := L.t^T.card
  let v := L.t^U.card
  have hsize : T.card + U.card = m := by
    rw [show U.card = (L.block b).1.card - T.card from card_sdiff_of_subset ht,
      Nat.add_sub_of_le (card_le_card ht),(L.block b).property]
  have he : u*v = base := by unfold u v; rw [← pow_add,hsize,L.pow]
  have hv : v ≤ u := pow_le_pow_of_le_one L.pos.le L.small (by omega)
  obtain ⟨hl,hr⟩ := gain_interval L.pos L.small L.pow hm
    (show u = L.t^(m/2) by unfold u; rw [hc]) hv he
  have hg := joint_floor hl hr he
  let H := table (hit T) (hit U) (rest L g b)
  obtain ⟨hA,hB,hJ⟩ := rest_cap L g ht
  have h₀ := table_total (hit T) (hit U) (rest L g b)
  rw [rest_empty L g ht,add_zero,rest_mass] at h₀
  have hj : 0 < H true true := by
    unfold H
    have hlo : 0.15 ≤ jointFloor m := by unfold jointFloor; split <;> norm_num
    linarith only [hA,hB,h₀,ha,hg,hlo,mass_id he]
  have hp := rest_nn L g b
  exact empty_corner_bound (amount_nn L g b) ha h₀ hj.le
    hJ hg
    (lost_product he hr hv h₀ hA hB hJ)
    (corner_info hp (hit T) (hit U) (rest_empty L g ht) hj) (MI_nonneg_of_isFinMeas hp _ _)
end
end Solution.Arms
