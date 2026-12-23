import Solution.Coupling.Threshold
import Solution.Coupling.Signed

/-!
# Choosing representatives and a clipping threshold

Charge for divergence on acceptance, the probability of rejection,
and the probability of separating two posterior draws. For an
adjacent pair of rows the reverse cost has the same mean as the
forward cost, by reversibility.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Real
open Rounding (δ)
noncomputable section

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ} (V : NLatent p)

structure Plan where
  assign : V.ι → V.ι
  cap : ℝ
  large : 1 ≤ cap

instance : CoeFun (Plan V) fun _ => V.ι → V.ι := ⟨Plan.assign⟩

def meanCost (g : Plan V) :=
  ∑ a, V.prior a * capLoss g.cap (row V a) (row V (g a))

def discrepancy (g : Plan V) :=
  ∑ a, V.prior a * rejected g.cap (row V a) (row V (g a))

lemma reverse_cost :
    (∑ a, ∑ b, edge V a b * shortfall (row V b) (row V a)) ≤
      log 2 * V.replicaDefect := by
  rw [sum_comm]
  apply le_trans _ (adjacent_cost V)
  exact le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [edge_comm])

variable {k : ℝ} (P : Rates k)

def pairCost (a b : V.ι) :=
  k * capLoss P.h (row V a) (row V b) + 4 * rejected P.h (row V a) (row V b)

lemma average_charge (hk : 0 ≤ k) :
    (∑ a, ∑ b, edge V a b * pairCost V P a b) ≤
      (k+P.A+1.951*P.B) * (log 2 * V.replicaDefect) := by
  have h := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ =>
    mul_le_mul_of_nonneg_left (row_charge P hk (row_pmf V a) (row_pmf V b)) (edge_nn V a b)
  simp only [mul_add,mul_left_comm (edge V _ _) k,mul_left_comm (edge V _ _) P.A,
    mul_left_comm (edge V _ _) P.B,sum_add_distrib,← mul_sum] at h
  have hv := ordered_variation V
  unfold variation at hv
  simp only [pairCost,mul_add,mul_left_comm (edge V _ _) k,sum_add_distrib,← mul_sum]
  linarith only [h,mul_le_mul_of_nonneg_left (adjacent_cost V) hk,
    mul_le_mul_of_nonneg_left (reverse_cost V) P.a_nn,mul_le_mul_of_nonneg_left hv P.b_nn]

theorem select_groups (hk : 0 ≤ k) :
    ∃ g : Plan V, k * meanCost V g + 4 * discrepancy V g + 2 * separation V g ≤
      (k+P.A+1.951*P.B+7.804) * (log 2 * V.replicaDefect) := by
  let u (a b : V.ι) := V.prior a * pairCost V P a b
  let J (a b : V.ι) := 2 * edge V a b
  have : Nonempty V.ι := by
    by_contra! h
    have ht := one V.prior_isPMF
    simp at ht
  obtain ⟨f,h⟩ := pivot u J (fun a b => mul_nonneg zero_le_two (edge_nn V a b))
    (row V) (row_pmf V)
  let g : Plan V := ⟨f,P.h,P.large⟩
  have hu (a b : V.ι) : row V a b * u a b =
      edge V a b * pairCost V P a b := by unfold u edge; ring
  have he (a b) : J a b * (2 * tvDist (row V a) (row V b)) =
      4 * (edge V a b * tvDist (row V a) (row V b)) := by unfold J; ring
  have ho : objective u J f = k * meanCost V g + 4 * discrepancy V g + 2 * separation V g := by
    simp only [objective,u,pairCost,J,mul_add,mul_left_comm (V.prior _) k,
      mul_left_comm (V.prior _) (4:ℝ),mul_assoc (2:ℝ) (edge V _ _),sum_add_distrib,← mul_sum]
    rfl
  refine ⟨g,?_⟩
  simp only [ho,hu,he,← mul_sum] at h
  have hv := ordered_variation V
  unfold variation at hv
  linarith only [h,hv,average_charge V P hk]

end
end Solution.Coupling
