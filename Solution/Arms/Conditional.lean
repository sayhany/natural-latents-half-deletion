import Solution.Arms.View
import Solution.Arms.Marginal
import Solution.Arms.Tangent
import Solution.Rounding.Product
import Solution.Coupling.Directed

/-!
# Total correlation of a tilted branch

For the divergence to the original product, only the event of
silence matters. Subtract the marginal divergences by the product
projection identity to obtain the conditional total correlation.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

lemma cost_of_tilt {Ω : Type} [Fintype Ω] [DecidableEq Ω] (p r : Ω → ℝ) (w : Ω)
    (hp : IsPMF p) (h : p w = blank (r w))
    (he : ∀ x, x ≠ w → p x = retain * r x) :
    Rounding.divg p r = shiftCost (r w) := by
  have hs (x : Ω) : p x * (log (p x)-log (r x)) = p x * log retain +
      if x = w then p w * (log (p w) - log (r w)) - p w * log retain else 0 := by
    by_cases hh : x = w
    · simp [hh]
    rw [if_neg hh,he x hh]
    by_cases ht : r x = 0
    · simp [ht]
    rw [log_mul rate_pos.ne' ht]
    ring
  rw [Rounding.divg,sum_congr rfl (fun x _ => hs x),sum_add_distrib,← sum_mul,
    mass_one hp,sum_ite_eq',if_pos (mem_univ w),h,shiftCost]
  unfold blank
  ring

variable {n m : ℕ} (L : Layout n m) (b : Bool)

lemma raw_ac : AbsCont (branch L b) (raw L b) := by
  intro x hx
  have hn : x ≠ 0 := by
    rintro rfl
    rw [raw_zero] at hx
    exact base_pos.ne' hx
  simp [branch,hx,hn]

lemma whole_cost : Rounding.divg (branch L b) (raw L b) = shiftCost base := by
  rw [cost_of_tilt _ _ (0 : Cube n) (branch_pmf L b)
    (by rw [branch_zero,raw_zero,zero_price]) (by intro x hx; simp [branch,hx]),raw_zero]

lemma row_cost (i : Fin n) :
    Rounding.divg (Rounding.marg (branch L b) i) (row L b i) =
      if i ∈ (L.block b).1 then shiftCost L.t else 0 := by
  have h (c : Bit) : Rounding.marg (branch L b) i c =
      retain * row L b i c + if c = 0 then 1-retain else 0 := by
    have hm : Rounding.marg (raw L b) i = row L b i := marg_tensor (row_pmf L b) i
    rw [← hm,Rounding.marg,Rounding.marg,push,push]
    simp [branch,raw,sum_add_distrib,← mul_sum,coordinateView,eq_comm]
  rw [cost_of_tilt _ _ 0 (Rounding.marg_pmf (branch_pmf L b) i)
    (by rw [h,if_pos rfl,blank,add_comm]) (by intro x hx; rw [h,if_neg hx,add_zero])]
  by_cases hi : i ∈ (L.block b).1
  · simp [row,hi]
  simp [row,hi,shiftCost,blank_one]

def branchRate (m : ℕ) (u : ℝ) := if m ≤ 3 then 0.0148 else 0.019 - 0.0054*u

/-- At two and three positions use Pinsker on each marginal. -/
lemma small_shift {r : ℝ} (hu : r ≤ blank L.t - L.t) (hr : 0 ≤ r) (ht : L.t < 1) :
    2*r^2 ≤ shiftCost L.t := by
  have hp := L.pos
  have hh : 0 < 1-L.t := by linarith
  have hb : 0 < retain * (1-L.t) := mul_pos rate_pos hh
  have he : blank L.t + retain*(1-L.t) = 1 := by unfold blank; ring
  have ht := row_trade (blank_pos hp.le).le hb.le hp hh (by ring) (blank L.t - L.t)
  simp only [mix,he,term,lg_eq_log_div,log_one,log_mul rate_pos.ne' hh.ne'] at ht
  have h₂ := log_pos one_lt_two
  field_simp at ht
  unfold shiftCost
  linarith only [ht,pow_le_pow_left₀ hr hu 2]

lemma saving :
    -(slope*log base) + log 2 * (0.0054*(1-L.t)) ≤ m * shiftCost L.t := by
  have hs := mul_le_mul_of_nonneg_left (slope_bound L.pos L.small) (Nat.cast_nonneg (α := ℝ) m)
  have ht := mul_le_mul_of_nonneg_left (Coupling.log_mean L.pos L.small)
    (Nat.cast_nonneg (α := ℝ) m)
  have he : (m:ℝ) * log L.t = log base := by rw [← log_pow,L.pow]
  rw [log_one] at ht
  have hn := sub_nonneg.mpr L.small
  have h₁ := mul_le_mul_of_nonneg_right log_base.2 hn
  have h₂ := mul_le_mul_of_nonneg_right log_two_lt_d9.le hn
  linarith only [hs,ht,he,congrArg (fun x => L.t*x) he,congrArg (fun x => slope*x) he,h₁,h₂,hn]

lemma conditional_bound (hm : 2 ≤ m) : tc (branch L b) ≤ branchRate m (1-L.t) := by
  have h := Rounding.projection (u := row L b) (branch_pmf L b) (raw_ac L b)
  rw [Rounding.total_entropy (branch_pmf L b)] at h
  change Rounding.divg (branch L b) (raw L b) = log 2 * tc (branch L b) + _ at h
  simp_rw [row_cost] at h
  rw [whole_cost,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,(L.block b).property,
    nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (log_pos one_lt_two)
  unfold branchRate
  split
  · rename_i hm'
    interval_cases m
    · have hu : L.t ≤ 0.38 := by
        apply le_of_sq_le_sq _ (by norm_num)
        rw [L.pow]
        norm_num [base]
      have hc := small_shift L (r := 0.0558) (by unfold blank retain; linarith only [hu])
        (by norm_num) (by linarith only [hu])
      push_cast at h
      linarith only [h,raw_estimate.2,hc,log_two_gt_d9]
    have hu : L.t ≤ 0.525 := by
      by_contra! hh
      have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.525) hh.le 3
      rw [L.pow] at ht
      norm_num [base] at ht
    have hc := small_shift L (r := 0.04275) (by unfold blank retain; linarith only [hu])
      (by norm_num) (by linarith only [hu])
    push_cast at h
    linarith only [h,raw_estimate.2,hc,log_two_gt_d9]
  linarith only [h,saving L,raw_estimate.1]

end
end Solution.Arms
