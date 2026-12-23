import Solution.Arms.AllHits
import Solution.Arms.RestHits

/-!
# Charging the omitted mass

Normalize the words outside the origin cell in the deleted arm.
Every marginal is capped by its original, unconditioned mass divided
by the remaining mass. Use the total hit count for the linear term.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

variable {n m : ℕ} (L : Layout n m) (b : Bool)
  {β : Type} [Fintype β] [DecidableEq β] (g : Cube n → β)

lemma reserve_cost (hc : margin L.t < a-amount L g b) :
    reserve m (1-L.t) (amount L g b) ≤ withinBlock (law L) g (L.block b).1 +
      condH (removed L g b) g (law L) + Hvar g (rest L g b) := by
  let Z := removed L g b
  let p := Rounding.slice (law L) Z true
  let M := a-amount L g b
  let w := margin L.t / M
  have hp : IsPMF p := Rounding.slice_pmf (law_pmf L) Z true
  have hv : push Z (law L) true = M := by
    rw [show M = mass (rest L g b) from (rest_mass L g b).symm,push,sum_filter]
    rfl
  have hnn : 0 ≤ margin L.t := div_nonneg
    (mul_nonneg rate_pos.le (sub_nonneg.mpr L.small)) (by norm_num)
  have hl : 0 < M := hnn.trans_lt hc
  have he : rest L g b = fun x => M * p x := by
    funext x
    rw [← hv]
    exact (Rounding.slice_mul (law_pmf L) Z true x).symm
  have hs (x) (hx : p x ≠ 0) : x ≠ 0 ∧ inside L b x :=
    rest_support L b g (by rw [he]; exact mul_ne_zero hl.ne' hx)
  have h₀ : p 0 = 0 := Classical.byContradiction fun h => (hs 0 h).1 rfl
  have h₁ (i) (hi : i ∈ (L.block b).1) : marg p i 1 ≤ w := by
    rw [show w = margin L.t / M from rfl,le_div_iff₀ hl,mul_comm,← bit_mass_arm L b hi]
    unfold marg push
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [show M * p x = rest L g b x from (congrFun he x).symm]
    unfold rest cut
    split
    · exact le_rfl
    exact (law_pmf L).nonneg x
  have h₂ := slices_cost L b g hp h₀ (fun x hx => (hs x hx).2) h₁ ((div_lt_one hl).mpr hc)
  have h₃ : M * hits p + amount L g b ≤ m * margin L.t := by
    rw [hits,mul_sum]
    simp_rw [← mul_assoc]
    have ht := rest_hits L b g
    rw [he,hits] at ht
    exact ht
  have ht : margin L.t = 0.455*(1-L.t) := by unfold margin retain; ring
  have hf := flag_cost (law_pmf L) g (L.block b).1 Z
  rw [hv] at hf
  have hh : Hvar g (rest L g b) = M * Hvar g p := by
    rw [he,Hvar,push_smul,H_smul (isFinMeas_push hp.nonneg) hl.le]
    rfl
  rw [hh,reserve,div_le_iff₀ (log_pos one_lt_two),debit,← ht]
  change M*toll - m*(M*loss w) - tariff*(m*margin L.t-amount L g b) ≤
    (withinBlock (law L) g (L.block b).1 + condH Z g (law L) + M*Hvar g p) * log 2
  change M * withinBlock p g _ ≤ _ at hf
  linarith only [mul_le_mul_of_nonneg_left h₂ hl.le,mul_le_mul_of_nonneg_left h₃ tariff_pos.le,
    mul_le_mul_of_nonneg_left hf (log_pos one_lt_two).le]

variable [Nonempty (DeletionSet n m)]

theorem reserve_bound (hc : margin L.t < a-amount L g b) :
    reserve m (1-L.t) (amount L g b) +
      (mix (amount L g b) (q+amount L g (!b)) - mix (amount L g b) q) +
      mix (a-amount L g b) (q+amount L g b) ≤ deletionMaxHardScore (m := m) (law L) g := by
  have hr := (recover_rest L g b).trans (le_sup'
    (fun D : DeletionSet n m => condH g (survivorBlockView D) (law L)) (mem_univ (L.block b)))
  unfold deletionMaxHardScore
  linarith only [reserve_cost L b g hc,flag_budget g L b,mark_budget L g b,hr]

end
end Solution.Arms
