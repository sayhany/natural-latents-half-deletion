import Solution.Arms.Mass
import Solution.Rounding.Product

/-!
# Counting nonzero bits under a product law

Discount each occurrence of a one by a factor of 7/8. The resulting
mass of nonzero words is a difference of two products. Scaling down
every marginal by v reduces the difference by a factor of at most v
in the sense that at least v times the original mass remains.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

def loss (w : ℝ) := (8*log (1-w/8) - log (1-w))/7

def tariff := -log (7/8)

def toll := tariff + 3*log 2 / 7

def debit (u x : ℝ) := (a-x)*loss (0.455*u/(a-x))

def reserve (m : ℕ) (u x : ℝ) :=
  ((a-x)*toll - m*debit u x - tariff*(m*(0.455*u)-x)) / log 2

lemma tariff_pos : 0 < tariff := neg_pos.mpr (log_neg (by norm_num) (by norm_num))

lemma loss_inc {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (hv : v < 1) : loss u ≤ loss v := by
  apply increasing h
  intro w hw hw'
  have h₁ : 0 < 1-w/8 := by linarith
  have h₂ : 0 < 1-w := by linarith
  have hd := ((((hasDerivAt_log h₁.ne').comp w (((hasDerivAt_id' w).div_const 8).const_sub 1)).const_mul 8).sub
    ((hasDerivAt_log h₂.ne').comp w ((hasDerivAt_id' w).const_sub 1))).div_const 7
  refine ⟨_,hd,?_⟩
  have hp : 0 < 8-w := by linarith
  field_simp
  linarith

lemma discount_scale {ι : Type} (S : Finset ι) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) {v : ℝ} (hv : 0 ≤ v) (ht : v ≤ 1) :
    v*((∏ i ∈ S, (1-p i/8)) - ∏ i ∈ S, (1-p i)) ≤
      (∏ i ∈ S, (1-v*p i/8)) - ∏ i ∈ S, (1-v*p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    have hl : 0 ≤ (∏ j ∈ S, (1-p j/8)) - ∏ j ∈ S, (1-p j) := by
      apply sub_nonneg.mpr (prod_le_prod (fun j _ => sub_nonneg.mpr (hu j)) _)
      intro j _
      linarith only [hp j]
    have hh : (∏ j ∈ S, (1-p j)) ≤ ∏ j ∈ S, (1-v*p j) :=
      prod_le_prod (fun j _ => sub_nonneg.mpr (hu j))
        (fun j _ => sub_le_sub_left (mul_le_of_le_one_left (hp j) ht) _)
    have he := mul_le_of_le_one_left (hp i) ht
    have h₁ := mul_le_mul (show 1-p i/8 ≤ 1-v*p i/8 by linarith only [he]) ih
      (mul_nonneg hv hl) (by linarith only [he,hu i])
    have h₂ := mul_le_mul_of_nonneg_left hh (mul_nonneg hv (hp i))
    linarith only [h₁,h₂]

lemma discount_trade {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (h : B < A) :
    log (A-B) ≤ (8*log A - log B)/7 - toll := by
  have hc := sub_pos.mpr h
  have h₁ := log_le_sub_one_of_pos (div_pos hc (mul_pos (by norm_num : (0:ℝ) < 7/8) ha))
  have h₂ := log_le_sub_one_of_pos (div_pos hb (mul_pos (by norm_num : (0:ℝ) < 1/8) ha))
  rw [log_div hc.ne' (by positivity),log_mul (by norm_num) ha.ne'] at h₁
  rw [log_div hb.ne' (by positivity),log_mul (by norm_num) ha.ne',
    show (1/8:ℝ) = (2^3)⁻¹ by norm_num,log_inv,log_pow] at h₂
  push_cast at h₂
  field_simp at h₁ h₂
  apply le_of_mul_le_mul_left _ ha
  unfold toll tariff
  linarith only [h₁,h₂]

lemma discount_price {ι : Type} (S : Finset ι) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) {v w Z : ℝ}
    (hv : 0 < v) (ht : v ≤ 1) (hc : ∀ i ∈ S, v*p i ≤ w) (hw : w < 1)
    (hz : 0 < Z)
    (he : Z = (∏ i ∈ S, (1-p i/8)) - ∏ i ∈ S, (1-p i)) :
    log v + log Z ≤ S.card*loss w - toll := by
  have h := discount_scale S p hp hu hv.le ht
  rw [← he] at h
  have h₁ (i) (hi : i ∈ S) : 0 < 1 - v*p i/8 := by linarith only [hc i hi,hw]
  have h₂ (i) (hi : i ∈ S) : 0 < 1 - v*p i := by linarith only [hc i hi,hw]
  have hl := mul_pos hv hz
  rw [← log_mul hv.ne' hz.ne']
  apply (log_le_log hl h).trans
  apply (discount_trade (prod_pos h₁) (prod_pos h₂) (sub_pos.mp (hl.trans_le h))).trans
  rw [log_prod (fun i hi => (h₁ i hi).ne'),log_prod (fun i hi => (h₂ i hi).ne')]
  have hs : (∑ i ∈ S, loss (v*p i)) ≤ ∑ _i ∈ S, loss w :=
    sum_le_sum fun i hi => loss_inc (mul_nonneg hv.le (hp i)) (hc i hi) hw
  rw [sum_const,nsmul_eq_mul] at hs
  simp only [loss,← sum_div,sum_sub_distrib,← mul_sum] at hs
  exact sub_le_sub hs le_rfl

end
end Solution.Arms
