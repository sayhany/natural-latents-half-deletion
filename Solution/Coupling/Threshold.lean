import Solution.Coupling.Endpoint
import Solution.Coupling.Shortfall

/-!
# Trading divergence for a smaller rejection probability

Retain the first row up to h times the second. The price of the
accepted divergence and the mass discarded is controlled by the
usual directed loss in both directions and a reduced variation fee.
The last two conditions on the coefficients come from the tangent
to the reverse divergence at likelihood ratio 1/c.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Real
open Rounding (δ)
noncomputable section

structure Rates (k : ℝ) where
  h : ℝ
  A : ℝ
  B : ℝ
  c : ℝ
  large : 1 ≤ h
  paid : k * log h ≤ 4
  pos : 0 < c
  a_nn : 0 ≤ A
  b_nn : 0 ≤ B
  slope : 4 ≤ A*(1-c)+B
  offset : B-A*log c ≤ k*(h-1)

variable {k : ℝ} (P : Rates k)

lemma reverse_tangent {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c)
    (hs : x = 0 → y = 0) : (1-c)*x + log c*y ≤ δ y x := by
  by_cases h : x = 0
  · simp [h,hs h,Rounding.δ]
  have ht := Rounding.δ_nonneg hy (mul_nonneg hc.le hx) (by simp [hc.ne',h])
  unfold Rounding.δ at ht ⊢
  rw [log_mul hc.ne' h] at ht
  linarith only [ht]

lemma above_cap {x y : ℝ} (hy : 0 ≤ y) (hx : P.h*y ≤ x) :
    k * δ (P.h*y) y + 4*(x-P.h*y) ≤ P.A * δ y x + P.B*(x-y) := by
  have hm : y ≤ P.h*y := le_mul_of_one_le_left hy P.large
  have hx' := hy.trans (hm.trans hx)
  have hl := reverse_tangent hx' hy P.pos (by intro h; linarith only [hm,hx,h,hy])
  have ht : k * δ (P.h*y) y ≤ 4*(P.h*y) - k*(P.h-1)*y := by
    rcases hy.eq_or_lt with h|h
    · simp [← h,Rounding.δ]
    rw [Rounding.δ,log_mul (zero_lt_one.trans_le P.large).ne' h.ne']
    linarith only [mul_le_mul_of_nonneg_right P.paid (hy.trans hm)]
  linarith only [ht,mul_le_mul_of_nonneg_left hl P.a_nn,mul_le_mul_of_nonneg_right P.slope hx',
    mul_le_mul_of_nonneg_right P.offset hy]

lemma cap_charge (hk : 0 ≤ k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    k * δ (min x (P.h*y)) y + 4*(x-min x (P.h*y)) ≤
      k * toll x y + P.A * toll y x + P.B*(x-min x y) := by
  have hm : y ≤ P.h*y := le_mul_of_one_le_left hy P.large
  rcases le_total x y with h|h
  · simp [toll,min_eq_left h,min_eq_right h,min_eq_left (h.trans hm),Rounding.δ]
  rw [toll,toll,min_eq_right h,min_eq_left h,show δ y y = 0 by simp [Rounding.δ],mul_zero,zero_add]
  rcases le_total (P.h*y) x with hh|hh
  · rw [min_eq_right hh]
    exact above_cap P hy hh
  rw [min_eq_left hh,sub_self,mul_zero,add_zero]
  rcases hy.eq_or_lt with e|e
  · rw [← e,mul_zero] at hh
    simp [← e,le_antisymm hh hx,Rounding.δ]
  apply divergence_endpoint e h hh hk P.a_nn P.b_nn
  simpa only [sub_self,mul_zero,add_zero] using above_cap P hy (le_refl (P.h*y))

variable {α : Type} [Fintype α]

def capLoss (h : ℝ) (u v : α → ℝ) := ∑ i, δ (min (u i) (h*v i)) (v i)
def rejected (h : ℝ) (u v : α → ℝ) := ∑ i, (u i - min (u i) (h*v i))

lemma row_charge (hk : 0 ≤ k) {u v : α → ℝ} (hu : IsPMF u) (hv : IsPMF v) :
    k * capLoss P.h u v + 4 * rejected P.h u v ≤
      k * shortfall u v + P.A * shortfall v u + P.B * tvDist u v := by
  have he (i) : u i - min (u i) (v i) = (u i - v i + |u i - v i|)/2 := by
    rcases le_total (u i) (v i) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have ht := sum_le_sum (s := univ) fun i _ => cap_charge P hk (hu.nonneg i) (hv.nonneg i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at ht
  simp only [← mul_sum] at ht
  have hh : (∑ i, (u i - min (u i) (v i))) = tvDist u v := by
    simp only [he,← sum_div,sum_add_distrib,sum_sub_distrib,one hu,one hv,sub_self,zero_add,tvDist]
  rw [hh] at ht
  exact ht

end
end Solution.Coupling
