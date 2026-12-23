import Solution.Arms.Interior
import Solution.Arms.Reserve
import Solution.Arms.ReservePrice
import Solution.Arms.OffDiagonal
import Solution.Arms.Recognition

/-!
# Combining three information charges with the recognition cost

Use the smaller of the two arm masses in the origin cell to
lower bound all three contributions to total correlation. Reveal
the other arm to charge the entropy of recognizing that cell.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section


variable {n m : ℕ} (L : Layout n m)
variable {β : Type} [Fintype β] [DecidableEq β] (g : Cube n → β)

variable [Nonempty (DeletionSet n m)]

lemma required_bound (hm : 2 ≤ m) (b : Bool) (hx : amount L g b ≤ threshold m) :
    required m (1-L.t) (amount L g b) +
      (mix (amount L g b) (q+amount L g (!b)) - mix (amount L g b) q) +
      mix (a-amount L g b) (q+amount L g b) ≤ deletionMaxHardScore (m := m) (law L) g := by
  have hn := amount_nn L g b
  have hu := sub_nonneg.mpr L.small
  by_cases h₂ : m = 2
  · subst m
    norm_num [threshold] at hx
    obtain ⟨V,hv,hV⟩ := outside_bound L g b hm (by linarith only [hx])
    rw [outer,if_neg (by decide)] at hV
    rw [required,if_pos rfl]
    exact (add_le_add_left (add_le_add_left hV _) _).trans (transfer_removed L g b hv)
  have hh : 0.455*(1-L.t) = margin L.t := by unfold margin retain; ring
  by_cases h₃ : m = 3
  · subst m
    rw [threshold,if_pos (by decide)] at hx
    have ht : 1-L.t ≤ 0.4754 := by
      by_contra! h
      have hv := pow_le_pow_left₀ L.pos.le (by linarith only [h] : L.t ≤ 0.5246) 3
      rw [L.pow] at hv
      norm_num [base] at hv
    have hc : margin L.t < a-amount L g b := by
      rw [← hh]; unfold a; linarith only [hx,ht]
    rw [required,if_neg (by decide),if_pos rfl]
    exact (add_le_add_left (add_le_add_left (reserve_three hu ht hn hx) _) _).trans
      (reserve_bound L b g hc)
  rw [threshold,if_neg (by omega)] at hx
  have ht : 1-L.t ≤ 0.384 := by
    by_contra! h
    have hv := (pow_le_pow_of_le_one L.pos.le L.small (show 4 ≤ m by omega)).trans
      (pow_le_pow_left₀ L.pos.le (by linarith only [h] : L.t ≤ 0.616) 4)
    rw [L.pow] at hv
    norm_num [base] at hv
  have hc : margin L.t < a-amount L g b := by
    rw [← hh]; unfold a; linarith only [hx,ht]
  rw [required,if_neg h₂,if_neg h₃]
  have h := reserve_many hu ht (by rw [sub_sub_cancel,L.pow] : (1-(1-L.t))^m = base) hn hx
  exact (add_le_add_left (add_le_add_left h _) _).trans (reserve_bound L b g hc)

lemma hard_bound (hm : 2 ≤ m) (b : Bool) (h : amount L g b ≤ amount L g (!b)) :
    target m (1-L.t) ≤ deletionMaxHardScore (m := m) (law L) g := by
  have hx := amount_nn L g b
  have ha := amount_le L g b
  have hz : 0 ≤ a-amount L g b := sub_nonneg.mpr ha
  have hh := sub_le_self a hx
  have hr : a-(a-amount L g b) ≤ amount L g b := by linarith only
  obtain ⟨T,ht,hT⟩ := inside_bound L g b hz hh hr (hr.trans h) hm
  obtain ⟨U,hu,hU⟩ := inside_bound L g (!b) hz hh (hr.trans h) (by rwa [Bool.not_not]) hm
  have hn (c : Bool) (S : Finset (Fin n)) : 0 ≤ insideCost L g c S :=
    condMI_nonneg (law_pmf L) _ _ _
  have hi : ∀ {r c : ℝ}, validTangent m r c →
      8*r*(c-0.786*(a-amount L g b)+(a-amount L g b)^2) ≤ log 2 * (insideCost L g b T + insideCost L g (!b) U) := by
    intro r c hv
    linarith only [hT hv,hU hv]
  refine hard_price hm (sub_nonneg.mpr L.small) hx ha h (add_nonneg (hn b T) (hn (!b) U))
    hi ?_ (required_bound L g hm b)
  unfold deletionMaxHardScore
  exact add_le_add ((add_le_add_right (cell_information L g b) _).trans (three_charges g L b ht hu))
    ((recognition L g b).trans (le_sup'
      (fun D : DeletionSet n m => condH g (survivorBlockView D) (law L)) (mem_univ (L.block b))))

theorem expensive (hm : 2 ≤ m) : target m (1-L.t) ≤ deletionMaxT (m := m) (law L) := by
  rw [deletionMaxT,dif_pos (law_pmf L)]
  apply le_ciInf
  intro f
  rcases le_total (amount L f true) (amount L f false) with h|h
  · exact hard_bound L f hm true h
  exact hard_bound L f hm false h
end
end Solution.Arms
