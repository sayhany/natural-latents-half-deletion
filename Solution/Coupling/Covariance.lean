import Solution.Coupling.Rows

/-!
# The variation of adjacent posterior rows

The discrepancy between the three-replica law and one step of the
posterior chain is a conditional covariance. Signed sums of these
covariances give the mean total variation along an edge.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Replicas
noncomputable section

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ} (V : NLatent p)

def triple (a b c : V.ι) := ∑ x, V.joint (a,x) * draw V x b * draw V x c

def variation := ∑ a, ∑ b, edge V a b * tvDist (row V a) (row V b)

lemma triple_comm (a b c : V.ι) : triple V a b c = triple V b a c := by
  exact sum_congr rfl fun x _ => by rw [joint_draw,joint_draw]; ring

omit [DecidableEq Ω] in
lemma covariance (a b c : V.ι) :
    triple V a b c - edge V a b * row V a c =
      ∑ x, V.joint (a,x) * (draw V x b - row V a b) * (draw V x c - row V a c) := by
  have ht : ∑ x, V.joint (a,x) = V.prior a := by
    simp only [NLatent.joint,← mul_sum,one (V.comp_isPMF a),mul_one]
  have he (x) : V.joint (a,x) * (draw V x b - row V a b) * (draw V x c - row V a c) =
      V.joint (a,x) * draw V x b * draw V x c -
      V.joint (a,x) * draw V x b * row V a c -
      V.joint (a,x) * draw V x c * row V a b +
      V.joint (a,x) * (row V a c * row V a b) := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← sum_mul,ht,← edge_eq]
  unfold triple edge
  ring

def separation (g : V.ι → V.ι) :=
  ∑ a, ∑ b, edge V a b * diff (g a) (g b)

end
end Solution.Coupling
