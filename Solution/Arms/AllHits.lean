import Solution.Arms.Exclusion
import Solution.Arms.RestrictedBlock

/-!
# A charge using every position of one arm

Conditional on the chosen class of words, its nonzero support and
upper bounds for its marginals are enough to price the code together
with the conditional total correlation.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

variable {n m : ℕ} {β : Type} [Fintype β] [DecidableEq β] {p : Cube n → ℝ}
  (L : Layout n m) (b : Bool) (g : Cube n → β)

lemma marg_zero {i : Fin n} (hs : ∀ x, p x ≠ 0 → x i = 0) : marg p i 1 = 0 := by
  apply sum_eq_zero
  intro x hx
  by_contra hh
  have h : x i = 1 := (mem_filter.mp hx).2
  exact zero_ne_one ((hs x hh).symm.trans h)

lemma slices_cost (hp : IsPMF p) (hzero : p 0 = 0)
    (hs : ∀ x, p x ≠ 0 → inside L b x)
    {w : ℝ} (hc : ∀ i ∈ (L.block b).1, marg p i 1 ≤ w) (hw : w < 1) :
    toll - m * loss w ≤ log 2 * (withinBlock p g (L.block b).1 + Hvar g p) + tariff * hits p := by
  let W := push g p
  let R := Rounding.slice p g
  have hv : IsPMF W := isPMF_push hp
  have he (c : β) :
      W c * (toll - m*loss w) ≤ log 2 * (W c * tc (R c)) - W c * log (W c) +
        tariff * (W c * hits (R c)) := by
    by_cases hz : W c = 0
    · simp [hz]
    have h₁ : 0 < W c := lt_of_le_of_ne (hv.nonneg c) (Ne.symm hz)
    have h₂ : W c ≤ 1 := (single_le_sum (fun j _ => hv.nonneg j) (mem_univ c)).trans_eq (mass_one hv)
    have ht (x) : W c * R c x ≤ p x := by
      unfold W R
      rw [Rounding.slice_mul hp]
      split
      · exact le_rfl
      exact hp.nonneg x
    have hs' (x) (hx : R c x ≠ 0) : p x ≠ 0 := (Rounding.slice_support hp hz hx).2
    have h₀ : R c 0 = 0 := Classical.byContradiction fun h => hs' 0 h hzero
    have hd (i) (hi : i ∉ (L.block b).1) : marg (R c) i 1 = 0 :=
      marg_zero fun x hx => hs x (hs' x hx) i hi
    have hj (i) (hi : i ∈ (L.block b).1) : W c * marg (R c) i 1 ≤ w := by
      apply le_trans _ (hc i hi)
      unfold marg push
      rw [mul_sum]
      exact sum_le_sum fun x _ => ht x
    have h := nonzero_charge (Rounding.slice_pmf hp g c) h₀ _ hd h₁ h₂ hj hw
    rw [(L.block b).property] at h
    linarith only [mul_le_mul_of_nonneg_left h h₁.le]
  have hr : (∑ c, W c * hits (R c)) = hits p :=
    Rounding.sum_slices hp g (fun _ x => loadBits x)
  have ht := sum_le_sum (s := univ) fun c _ => he c
  rw [← sum_mul,mass_one hv,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hr] at ht
  rw [block_cost hp g L b hs,Hvar,mul_add,Rounding.entropy_log hv]
  unfold W R at ht
  linarith only [ht]

end
end Solution.Arms
