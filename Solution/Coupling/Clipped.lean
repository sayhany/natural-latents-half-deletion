import Solution.Coupling.Group
import Solution.Coupling.Clip
import Solution.Coupling.Comparison

/-!
# The information cost of accepting a transition

On rejection the comparison measure agrees with the joint law.
On acceptance the discrepancy is exactly the divergence of the
capped row to the representative used in the grouping objective.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Real
open Rounding (δ)
noncomputable section

lemma scale_distance {x y w : ℝ} (ha : y = 0 → x = 0) :
    δ (w*x) (w*y) = w * δ x y := by
  by_cases hw : w = 0
  · simp [hw,Rounding.δ]
  by_cases hx : x = 0
  · simp [hx,Rounding.δ]
  rw [Rounding.δ,Rounding.δ,log_mul hw hx,log_mul hw (mt ha hx)]
  ring

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ} (V : NLatent p)
variable (g : Plan V)

lemma conditional_charge (a d : V.ι) :
    (∑ c, δ (edge V a d * coin V g a d c) (major V g (a,c) * prediction V g c d)) =
      V.prior a * δ (min (row V a d) (g.cap * row V (g a) d)) (row V (g a) d) := by
  rw [Fintype.sum_sum_type]
  have h (j : V.ι) : δ (edge V a d * coin V g a d (Sum.inr j))
      (major V g (a,Sum.inr j) * prediction V g (Sum.inr j) d) = 0 := by
    by_cases ha : a = j
    · subst j
      rw [coin,major,if_pos rfl,if_pos rfl,prediction,mul_assoc,fallback_mul,
        edge,residual,mul_assoc]
      simp [Rounding.δ]
    simp [coin,major,ha,Rounding.δ]
  simp only [h,sum_const_zero,add_zero]
  rw [sum_eq_single (g a)]
  · rw [coin,major,if_pos rfl,if_pos rfl,prediction,edge,mul_assoc,accepted_mass]
    apply scale_distance
    intro h₀
    rw [h₀,mul_zero,min_eq_right ((row_pmf V a).nonneg _)]
  · intro j _ hj
    simp [coin,major,Ne.symm hj,Rounding.δ]
  simp

theorem conditional_information {Ξ : Type} [Fintype Ξ] {m : Ξ → ℝ} (hm : IsPMF m)
    (A D : Ξ → V.ι) (C : Ξ → Label V)
    (he : ∀ d a c, push (fun i => (D i,A i,C i)) m (d,a,c) =
      edge V a d * coin V g a d c) :
    Real.log 2 * condMI D A C m ≤ meanCost V g := by
  apply (comparison hm D A C _ _ (major_nn V g) (predict_pmf V g)
    (fun i hi => coin_support V g _ _ _ (by
      rw [← he]
      exact (push_pos hm (fun w => (D w,A w,C w)) hi).ne'))).trans
  simp only [Fintype.sum_prod_type,he,conditional_charge]
  rw [sum_comm]
  simp only [← mul_sum,meanCost,capLoss,le_refl]

end
end Solution.Coupling
