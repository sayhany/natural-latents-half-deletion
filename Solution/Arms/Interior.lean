import Solution.Arms.Flags
import Solution.Arms.Cubic

/-!
# A uniform price for dependence inside one arm

Split the active block as evenly as possible. Conditional on the
cell containing zero, the two hit indicators have a positive
association as long as most of both arms have been retained.
Measure it with a family of binary information tangents.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section


variable {n m : ℕ} (L : Layout n m)
variable {β : Type} [Fintype β] [DecidableEq β] (g : Cube n → β)

lemma inside_estimate {b : Bool} {T : Finset (Fin n)} (ht : T ⊆ (L.block b).1)
    {z : ℝ} (hz : 0 ≤ z) (ha : z ≤ a) (hr : a-z ≤ amount L g b)
    (hs : a-z ≤ amount L g (!b)) (hm : 2 ≤ m) (hc : T.card = m/2)
    {r c : ℝ} (h : validTangent m r c) :
    4*r*(c - 0.786*z + z^2) ≤ log 2 * insideCost L g b T := by
  let U := (L.block b).1 \ T
  let u := L.t^T.card
  let v := L.t^U.card
  have he : T.card + U.card = m := by
    rw [show U.card = m - T.card by rw [show U = (L.block b).1 \ T from rfl,
      card_sdiff_of_subset ht,(L.block b).property]]
    omega
  have h₁ : u*v = base := by unfold u v; rw [← pow_add,he,L.pow]
  have h₂ : v ≤ u := pow_le_pow_of_le_one L.pos.le L.small (by omega)
  have hi := gain_interval L.pos L.small L.pow hm (show u = L.t^(m/2) by unfold u; rw [hc]) h₂ h₁
  have hu : 0 ≤ u := pow_nonneg L.pos.le _
  have hv : 0 ≤ v := pow_nonneg L.pos.le _
  let p := originCell L g
  let H := table (hit T) (hit U) p
  have hn (i j : Bool) : 0 ≤ H i j := isFinMeas_push (cell_nn L g) _
  have ht' : mass p ≤ 1 := (sum_le_sum fun x _ => cell_le L g x).trans (mass_one (law_pmf L)).le
  obtain ⟨hx,hy,hp⟩ := hit_caps L g ht
  have hw : a+q-z ≤ H false false := by
    rw [show H false false = q + amount L g (!b) from hit_cell L g ht]
    linarith only [hs]
  have hd := determinant (hn true true) (hn true false) (hn false true) hz ha hu hv h₁
    (hr.trans (hit_union L g ht).ge) hw hx hy
  have hm' : H true true + H true false + (H false true + H false false) = mass p := by
    rw [← add_assoc]
    exact table_total _ _ _
  have hvar := mass_variance (add_nonneg (hn true true) (hn true false))
    (add_nonneg (hn false true) (hn false false)) hm' ht' hp
    (margin_bound hu)
  rw [← hm',← add_assoc] at hvar
  have hgain := tangent_value h h₁ hi.1 hi.2
  have htang := tangent (hit T) (hit U) (cell_nn L g) r
  unfold insideCost
  rw [condMI_eq_sum_MI_fibers (law_pmf L)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (single_le_sum (fun z _ => MI_nonneg_of_isFinMeas (cut_meas (law_pmf L) g z) _ _)
      (mem_univ (g 0))) (log_pos one_lt_two).le)
  change _ ≤ log 2 * MI (hit T) (hit U) (originCell L g)
  dsimp only at htang
  linarith only [htang,mul_le_mul_of_nonneg_left hvar (sq_nonneg r),
    mul_le_mul_of_nonneg_left hgain h.1,mul_le_mul_of_nonneg_left hd h.1]

lemma inside_bound (b : Bool) {z : ℝ} (hz : 0 ≤ z) (ha : z ≤ a)
    (hr : a-z ≤ amount L g b) (hs : a-z ≤ amount L g (!b)) (hm : 2 ≤ m) :
    ∃ T ⊆ (L.block b).1, ∀ {r c : ℝ}, validTangent m r c →
      4*r*(c - 0.786*z + z^2) ≤ log 2 * insideCost L g b T := by
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (s := (L.block b).1) (n := m/2)
    (by rw [(L.block b).property]; omega)
  exact ⟨T,ht,inside_estimate L g ht hz ha hr hs hm hc⟩
end
end Solution.Arms
