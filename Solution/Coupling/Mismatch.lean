import Solution.Coupling.Channel
import stoch_to_det.SharedRace.Definitions

/-!
# Disagreement of two independent clipped labels

If neither draw rejects and their representatives agree, the labels
are equal. The two rejection probabilities and the crossing probability
therefore suffice.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Replicas SharedRace
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] in
lemma diff_range (a b : α) : 0 ≤ diff a b ∧ diff a b ≤ 1 := by
  unfold diff
  split <;> norm_num

lemma diff_sum {r : α → ℝ} (hr : IsPMF r) (a : α) :
    ∑ b, r b * diff a b = 1 - r a := by
  have he (b) : r b * diff a b = r b - if a = b then r b else 0 := by
    by_cases h : a = b <;> simp [h,diff]
  simp [he,sum_sub_distrib,one hr]

lemma mismatch_eq {r : α → ℝ} (hr : IsPMF r) :
    1 - ∑ a, (r a)^2 = ∑ a, r a * ∑ b, r b * diff a b := by
  simp only [diff_sum hr,mul_sub,mul_one,sum_sub_distrib,one hr,sq]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ} (V : NLatent p)
variable (g : Plan V)

def fail (x : Ω) :=
  ∑ a, ∑ d, draw V x a * draw V x d * (1 - accept V g a d)

lemma fail_mean : ∑ x, p x * fail V g x = discrepancy V g := by
  rw [show fail V g = (fun x => ∑ a, ∑ d, draw V x a * draw V x d *
    (1 - accept V g a d)) from rfl,edge_expect V (fun a d => 1 - accept V g a d)]
  apply sum_congr rfl
  intro a _
  change ∑ d, edge V a d * (1 - accept V g a d) = V.prior a * gap V g a
  rw [← residual_sum,mul_sum]
  exact sum_congr rfl fun d _ => mul_assoc _ _ _

lemma channel_test (x : Ω) (f : Label V → ℝ) (h : ∀ c, 0 ≤ f c ∧ f c ≤ 1) :
    ∑ c, channel V g x c * f c ≤
      (∑ a, draw V x a * f (.inl (g a))) + fail V g x := by
  rw [channel_expect,fail,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have he : draw V x a * f (.inl (g a)) =
      ∑ d, draw V x a * draw V x d * f (.inl (g a)) := by
    rw [← sum_mul,← mul_sum,one (draw_pmf V x),mul_one]
  rw [he,← sum_add_distrib]
  apply sum_le_sum
  intro d _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ((draw_pmf V x).nonneg _) ((draw_pmf V x).nonneg _))
  have ht := (accept_range V g a d).2
  linarith only [mul_le_mul_of_nonneg_left (h (.inr a)).2 (sub_nonneg.mpr ht),
    mul_nonneg (sub_nonneg.mpr ht) (h (.inl (g a))).1]

lemma mismatch_point (x : Ω) :
    1 - ∑ c, (channel V g x c)^2 ≤
      (∑ a, ∑ d, draw V x a * draw V x d * diff (g a) (g d)) + 2 * fail V g x := by
  let r := channel V g x
  have hr : IsPMF r := channel_pmf V g x
  have hh (c) : 0 ≤ ∑ t, r t * diff c t ∧ ∑ t, r t * diff c t ≤ 1 := by
    refine ⟨sum_nonneg (fun t _ => mul_nonneg (hr.nonneg t) (diff_range c t).1),?_⟩
    rw [diff_sum hr]
    exact sub_le_self _ (hr.nonneg _)
  have he (a d : V.ι) :
      diff (Sum.inl (g a) : Label V) (Sum.inl (g d)) = diff (g a) (g d) := by simp [diff]
  rw [mismatch_eq hr]
  apply (channel_test V g x _ hh).trans
  rw [two_mul,← add_assoc]
  apply add_le_add_left
  have ht := sum_le_sum (s := univ) fun a _ =>
    mul_le_mul_of_nonneg_left (channel_test V g x (diff (.inl (g a))) (diff_range _))
      ((draw_pmf V x).nonneg a)
  simp only [he,mul_add,sum_add_distrib,← sum_mul,one (draw_pmf V x),one_mul] at ht
  apply ht.trans_eq
  simp only [mul_sum,mul_assoc]

theorem mismatch_bound :
    categoricalMismatch p (channel V g) ≤ separation V g + 2 * discrepancy V g := by
  apply (sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left
    (mismatch_point V g x) (V.base_isPMF.nonneg x)).trans
  simp only [mul_add,sum_add_distrib,mul_left_comm (p _) (2:ℝ),← mul_sum (a := (2:ℝ)),
    fail_mean,edge_expect V (fun a d => diff (g a) (g d))]
  exact le_rfl

end
end Solution.Coupling
