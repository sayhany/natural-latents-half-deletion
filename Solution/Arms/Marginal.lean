import Solution.Arms.Mass

/-!
# Divergence to the original product

The cost of adding a blank atom to a binary row with silence
probability t is at least a constant times -log t. Summing over
the active positions gives the same bound with base replacing t.
Subtract this saving from the divergence for the whole product.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

def slope := retain * log retain + 1 - retain
def shiftCost (u : ℝ) :=
  blank u * (log (blank u) - log u) + retain * (1-u) * log retain

lemma log_from_term {t l r : ℝ} (hl : l ≤ term t) (hr : term t ≤ r) :
    l*log 2 ≤ -(t*log t) ∧ -(t*log t) ≤ r*log 2 := by
  have hh : term t = -(t*log t) / log 2 := by rw [term,lg_eq_log_div,← mul_div_assoc,neg_div]
  rw [hh] at hl hr
  exact ⟨(le_div_iff₀ (log_pos one_lt_two)).mp hl,(div_le_iff₀ (log_pos one_lt_two)).mp hr⟩

lemma log_base : -1.93518 ≤ log base ∧ log base ≤ -1.93516 := by
  have h := log_from_term baseTerm.1 baseTerm.2
  rw [show (144400/1000000:ℝ) = base by norm_num [base]] at h
  unfold base at h ⊢
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

lemma log_retain : -0.0943109 ≤ log retain ∧ log retain ≤ -0.0943105 := by
  have h := log_from_term rateTerm.1 rateTerm.2
  rw [show (910000/1000000:ℝ) = retain by norm_num [retain]] at h
  unfold retain at h ⊢
  constructor <;> linarith only [h.1,h.2,log_two_gt_d9,log_two_lt_d9]

lemma slope_bound {u : ℝ} (hp : 0 < u) (hu : u ≤ 1) :
    -(slope+0.00392)*log u + 0.00392*(u-1) ≤ shiftCost u := by
  have h : -shiftCost u - (slope+0.00392)*log u + 0.00392*(u-1) ≤
      -shiftCost 1 - (slope+0.00392)*log 1 + 0.00392*(1-1) := by
    apply increasing hu (fun t => -shiftCost t - (slope+0.00392)*log t + 0.00392*(t-1))
    intro t hx ht
    have ht₀ := hp.trans_le hx
    have hb := blank_pos ht₀.le
    have h₀ : HasDerivAt blank retain t := by
      have h := (((hasDerivAt_id' t).const_mul retain).const_add (1-retain))
      rw [mul_one] at h
      exact h
    have hd := ((((h₀.mul (((hasDerivAt_log hb.ne').comp t h₀).sub
      (hasDerivAt_log ht₀.ne'))).add
        ((((hasDerivAt_id' t).const_sub 1).const_mul retain).mul_const (log retain))).neg).sub
          ((hasDerivAt_log ht₀.ne').const_mul (slope+0.00392))).add
            (((hasDerivAt_id' t).sub_const 1).const_mul 0.00392)
    refine ⟨_,hd,?_⟩
    have h₁ := log_le_sub_one_of_pos (div_pos hb ht₀)
    rw [log_div hb.ne' ht₀.ne'] at h₁
    field_simp at h₁
    have h₂ := mul_le_mul_of_nonneg_left log_retain.2 (sub_nonneg.mpr ht)
    have he : blank t = 1-0.91+0.91*t := by unfold blank retain; ring
    have hs : t*(log (blank t)-log t) + (1-t)*log retain ≤ -0.00431*(1-t) := by
      linarith only [h₁,h₂,he,ht]
    simp only [Pi.sub_apply,Function.comp_apply]
    field_simp
    unfold slope
    unfold retain at hs ⊢
    linarith only [hs,he,ht]
  rw [show shiftCost 1 = 0 by simp [shiftCost,blank_one],log_one] at h
  linarith only [h]

lemma raw_estimate : shiftCost base + slope * log base ≤ log 2 * 0.019 ∧
    shiftCost base ≤ 0.02121 := by
  have h₁ := log_from_term center.1 center.2
  rw [show (221404/1000000:ℝ) = q by norm_num [q]] at h₁
  have hq : log q ≤ -1.50776 := by
    unfold q at h₁ ⊢
    linarith only [h₁.1,log_two_gt_d9]
  have hb := log_base
  have hr := log_retain
  have hs : 0.004177 ≤ slope := by unfold slope retain; unfold retain at hr; linarith only [hr.1]
  have ht := mul_le_mul hs (neg_le_neg hb.2) (by norm_num) (by linarith)
  rw [shiftCost,zero_price]
  simp only [base,q,retain] at hq hb hr ht ⊢
  constructor <;> linarith only [hq,hb.1,hr.2,ht,log_two_gt_d9]

end
end Solution.Arms
