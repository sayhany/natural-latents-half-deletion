import Solution.Coupling.Ordering
import Solution.Coupling.Energy

/-!
# Weight ranks by the energy of a coordinate

The weights decrease up to the posterior probability and increase
thereafter. Split the ordered atoms at that probability, and use the
prefix bound on each side.
-/

namespace Solution.Coupling.Ordered
open stoch_to_det Finset Real
open Rounding (δ)
noncomputable section

lemma energy_left {x y z : ℝ} (h : 0 ≤ y) (l : y ≤ z) (u : z ≤ x) :
    energy x z ≤ energy x y := by
  have hx := h.trans (l.trans u)
  rcases hx.eq_or_lt with e|e
  · rw [show z = y by linarith]
  have hz := h.trans l
  rw [energy_formula,energy_formula,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr l) (add_nonneg
    (mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ x+2*y by positivity))
    (mul_nonneg (sub_nonneg.mpr (l.trans u)) (show 0 ≤ x+2*x by positivity)))]

lemma energy_right {x y z : ℝ} (h : 0 ≤ x) (l : x ≤ y) (u : y ≤ z) :
    energy x y ≤ energy x z := by
  rcases (h.trans l).eq_or_lt with e|e
  · rw [show y = x by linarith]
    simpa only [energy,dev,sub_self,zero_div,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero] using energy_nn h (h.trans (l.trans u))
  have hz := e.trans_le u
  rw [energy_formula,energy_formula,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr u) (add_nonneg
    (mul_nonneg (sub_nonneg.mpr (l.trans u)) (show 0 ≤ x+2*y by positivity))
    (mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ x+2*x by positivity)))]

variable {α : Type} [Fintype α] {q : α → ℝ}

lemma position (hq : IsPMF q) (v : α → ℝ) (hv : ∀ i, 0 ≤ v i) {x : ℝ} (hx : 0 ≤ x) :
    (∑ i, q i * energy x (v i)) ≤ 2 * ∑ i, q i * energy x (v i) *
      ((below q v (v i))^2 + (above q v (v i))^2) := by
  classical
  let S := univ.filter fun i => v i ≤ x
  have hs (i) : i ∈ S ↔ v i ≤ x := by simp [S]
  have hc (i) : i ∈ Sᶜ ↔ x < v i := by simp [S]
  let f (i) := energy x (v i)
  have h₁ := lower_set q v hq f S
    (fun i hi j hj => (hs j).mpr (hj.trans ((hs i).mp hi)))
    (fun i _ j hj he => energy_left (hv i) he ((hs j).mp hj))
    0 le_rfl (fun i _ => energy_nn hx (hv i))
  have h₂ := lower_set q (fun i => -v i) hq f Sᶜ
    (fun i hi j hj => (hc j).mpr (((hc i).mp hi).trans_le (neg_le_neg_iff.mp hj)))
    (fun i _ j hj he => energy_right hx ((hc j).mp hj).le (neg_le_neg_iff.mp he))
    0 le_rfl (fun i _ => energy_nn hx (hv i))
  simp_rw [reverse_balance] at h₂
  have hh := add_le_add h₁ h₂
  rw [sum_add_sum_compl] at hh
  simp only [f,balance,bracket,mul_sub,mul_left_comm _ (6:ℝ),sum_sub_distrib,
    ← mul_sum,← sum_mul] at hh
  linarith only [hh]

end
end Solution.Coupling.Ordered
