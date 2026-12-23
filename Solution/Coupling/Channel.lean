import Solution.Coupling.Soft

/-!
# The posterior channel of the clipped label
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Replicas
noncomputable section

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ} (V : NLatent p)
variable (g : Plan V)

def channel (x : Ω) (c : Label V) :=
  ∑ a, ∑ d, draw V x a * draw V x d * coin V g a d c

lemma channel_pmf (x : Ω) : IsPMF (channel V g x) := by
  have hx := draw_pmf V x
  refine ⟨fun c => sum_nonneg fun a _ => sum_nonneg fun d _ =>
    mul_nonneg (mul_nonneg (hx.nonneg a) (hx.nonneg d)) ((coin_pmf V g a d).nonneg c),?_⟩
  unfold mass channel
  rw [sum_comm]
  have ht (a) :
      (∑ c, ∑ d, draw V x a * draw V x d * coin V g a d c) = draw V x a := by
    rw [sum_comm]
    simp only [← mul_sum,fun d => one (coin_pmf V g a d),mul_one,one hx]
  simp only [ht,one hx]

omit [DecidableEq Ω] in
lemma channel_expect (x : Ω) (f : Label V → ℝ) :
    ∑ c, channel V g x c * f c =
    ∑ a, ∑ d, draw V x a * draw V x d *
      (accept V g a d * f (.inl (g a)) + (1 - accept V g a d) * f (.inr a)) := by
  simp only [channel,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  simp [Fintype.sum_sum_type,coin,mul_add]
  ring

lemma edge_expect (f : V.ι → V.ι → ℝ) :
    (∑ x, p x * ∑ a, ∑ d, draw V x a * draw V x d * f a d) =
      ∑ a, ∑ d, edge V a d * f a d := by
  simp only [mul_sum,edge_eq,sum_mul,joint_draw]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun x _ => by ring

lemma channel_law :
    push (fun w => (C V w,B V w,X V w)) (experiment V g) =
      extendLaw V.joint (fun z => channel V g z.2) := by
  apply law_by_test
  intro f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  change (∑ a, ∑ d, (three V (b,(a,d),x) * coin V g a d c) * f (c,b,x)) =
    V.joint (b,x) * channel V g x c * f (c,b,x)
  simp only [three_formula,joint_draw,channel,mul_sum,sum_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun d _ => by ring

lemma channel_markov :
    condMI (B V) (C V) (X V) (experiment V g) = 0 :=
  le_antisymm ((process (experiment_pmf V g) (B V) (fun i => (A V i,D V i,C V i))
    (X V) (fun z => z.2.2)).trans_eq (test_markov V g))
    (condMI_nonneg (experiment_pmf V g) _ _ _)

end
end Solution.Coupling
