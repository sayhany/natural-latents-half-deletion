import Solution.Coupling.Pivot
import Solution.Coupling.Scoring
import Solution.Quadratic

/-!
# Posterior transition probabilities

Given latent value a, draw a word and resample the latent from its
posterior. These transition probabilities form a reversible chain with
stationary law the latent prior. Its edge law is the joint law of two
independent posterior draws on the same word.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Replicas
noncomputable section

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ} (V : NLatent p)

def draw (x : Ω) (a : V.ι) :=
  if p x = 0 then V.prior a else V.post a x

lemma draw_pmf (x : Ω) : IsPMF (draw V x) := by
  by_cases hz : p x = 0
  · simpa only [show draw V x = V.prior by ext; simp [draw,hz]] using V.prior_isPMF
  have hp := V.base_isPMF.nonneg x
  refine ⟨fun i => by simp only [draw,if_neg hz]; exact V.post_nonneg _ _, ?_⟩
  simp only [mass,draw,if_neg hz,V.sum_post_of_pos x (hp.lt_of_ne (Ne.symm hz))]

def row (a b : V.ι) := ∑ x, V.comp a x * draw V x b

def edge (a b : V.ι) := V.prior a * row V a b

lemma joint_draw (x : Ω) (a : V.ι) : V.joint (a,x) = p x * draw V x a := by
  by_cases hx : p x = 0
  · rw [hx,zero_mul]
    by_contra h
    have ht := push_pos V.joint_isPMF (fun i => i.2) h
    rw [V.push_snd_joint,hx] at ht
    exact lt_irrefl _ ht
  rw [draw,if_neg hx,NLatent.post,mul_div_cancel₀ _ hx]
  rfl

lemma draw_mul (w : V.ι × Ω) (b : V.ι) :
    V.joint w * draw V w.2 b = V.replicaLaw ((b,w.1),w.2) := by
  rcases w with ⟨a,x⟩
  rw [joint_draw]
  by_cases h : p x = 0 <;> simp [NLatent.replicaLaw,draw,h] <;> ring

lemma row_pmf (a : V.ι) : IsPMF (row V a) := by
  refine ⟨fun b => sum_nonneg (fun x _ => mul_nonneg ((V.comp_isPMF a).nonneg _)
    ((draw_pmf V x).nonneg _)),?_⟩
  rw [mass]
  unfold row
  rw [sum_comm]
  simp only [← mul_sum,fun x => one (draw_pmf V x),mul_one,one (V.comp_isPMF a)]

lemma edge_nn (a b : V.ι) : 0 ≤ edge V a b :=
  mul_nonneg (V.prior_isPMF.nonneg _) ((row_pmf V a).nonneg _)

omit [DecidableEq Ω] in
lemma edge_eq (a b : V.ι) : edge V a b = ∑ x, V.joint (a,x) * draw V x b := by
  simp only [edge,row,mul_sum,← mul_assoc,NLatent.joint]

lemma edge_comm (a b : V.ι) : edge V a b = edge V b a := by
  rw [edge_eq,edge_eq]
  exact sum_congr rfl fun x _ => by rw [joint_draw,joint_draw]; ring

lemma row_support {a : V.ι} {x : Ω} (h : V.joint (a,x) ≠ 0) :
    AbsCont (draw V x) (row V a) := by
  intro b hb
  have h₁ : V.joint (a,x) * draw V x b ≤ edge V a b := by
    rw [edge_eq]
    exact single_le_sum (fun y _ => mul_nonneg (V.joint_isPMF.nonneg _)
      ((draw_pmf V y).nonneg _)) (mem_univ x)
  rw [edge,hb,mul_zero] at h₁
  exact (mul_eq_zero.mp (h₁.antisymm (mul_nonneg (V.joint_isPMF.nonneg _)
    ((draw_pmf V x).nonneg _)))).resolve_left h

abbrev PairSpace := (V.ι × V.ι) × Ω

lemma row_replica : predicts V.replicaLaw (fun u => u.1.2) (fun u => u.1.1) (row V) := by
  intro b a
  have he : push (fun u : PairSpace V => u.1.1) V.replicaLaw = V.prior :=
    (V.push_replica_first_lift Prod.fst).trans V.push_fst_joint
  rw [he,← edge,edge_eq]
  rw [push,sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Prod.mk.injEq,ite_and]
  rw [sum_comm]
  simp only [← ite_sum_zero]
  simp only [sum_ite_eq',mem_univ,if_true]
  apply sum_congr rfl
  intro x _
  rw [draw_mul V (a,x)]
  exact V.replicaLaw_swap_equiv ((b,a),x)

lemma draw_replica : predicts V.replicaLaw (fun u => u.1.2)
    (fun u => (u.2,u.1.1)) (fun y => draw V y.1) := by
  intro b y
  obtain ⟨x,a⟩ := y
  have he : push (fun u : PairSpace V => (u.2,u.1.1)) V.replicaLaw (x,a) = V.joint (a,x) := by
    rw [V.push_replica_first_lift (fun u => (u.2,u.1))]
    simp only [push,sum_filter,Fintype.sum_prod_type,Prod.mk.injEq,ite_and]
    rw [sum_comm]
    simp
  rw [he,draw_mul V (a,x)]
  unfold push
  rw [sum_eq_single ((a,b),x)]
  · exact V.replicaLaw_swap_equiv ((b,a),x)
  · rintro ⟨⟨i,j⟩,y⟩ hu hn
    simp only [mem_filter,Prod.mk.injEq] at hu
    exact (hn (by simp [hu.2.1,hu.2.2.1,hu.2.2.2])).elim
  · simp

lemma replica_eq (a b : V.ι) (x : Ω) :
    V.replicaLaw ((a,b),x) = V.joint (a,x) * draw V x b := by
  rw [draw_mul V (a,x)]
  exact V.replicaLaw_swap_equiv ((b,a),x)

lemma defect_kl : V.replicaDefect = ∑ a, ∑ x, V.joint (a,x) * KL (draw V x) (row V a) := by
  have hp := V.replicaLaw_isPMF
  rw [NLatent.replicaDefect,condMI_eq_condH_sub_pair hp,
    (row_replica V).cond hp,(draw_replica V).cond hp,neg_sub_neg,← sum_sub_distrib,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [KL,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [replica_eq]
  by_cases ha : V.joint (a,x) = 0
  · simp [ha]
  by_cases hb : draw V x b = 0
  · simp [hb]
  have hc : row V a b ≠ 0 := mt (row_support V ha b) hb
  simp only [lg_eq_log_div,Real.log_div hb hc]
  ring

end
end Solution.Coupling
