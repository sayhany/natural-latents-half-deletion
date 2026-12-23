import Solution.Coupling.Information

/-!
# Adjoining a finite randomized observation
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset
noncomputable section

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {p : Ω → ℝ} {k : Ω → α → ℝ}

def extendLaw (p : Ω → ℝ) (k : Ω → α → ℝ) (u : α × Ω) := p u.2 * k u.2 u.1

omit [DecidableEq α] in
lemma extend_pmf (hp : IsPMF p) (hk : ∀ x, IsPMF (k x)) : IsPMF (extendLaw p k) := by
  refine ⟨fun u => mul_nonneg (hp.nonneg _) ((hk _).nonneg _),?_⟩
  rw [mass,Fintype.sum_prod_type,sum_comm]
  simp only [extendLaw,← mul_sum,fun x => one (hk x),mul_one,one hp]

omit [DecidableEq α] in
lemma extend_snd [DecidableEq Ω] (p : Ω → ℝ) (hk : ∀ x, IsPMF (k x)) :
    push Prod.snd (extendLaw p k) = p := by
  funext x
  simp [push,sum_filter,Fintype.sum_prod_type,extendLaw,← mul_sum,one (hk x)]

lemma extend_prediction (p : Ω → ℝ) (hk : ∀ x, IsPMF (k x)) (Z : Ω → β)
    (r : β → α → ℝ) (he : ∀ i, k i = r (Z i)) :
    predicts (extendLaw p k) Prod.fst (fun i => Z i.2) r := by
  intro a b
  have hh : push (fun i : α × Ω => Z i.2) (extendLaw p k) b = push Z p b := by
    rw [push,sum_filter,Fintype.sum_prod_type,sum_comm,push,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : Z x = b <;> simp [extendLaw,hx,← mul_sum,one (hk x)]
  rw [hh,push,sum_filter,Fintype.sum_prod_type,push,sum_filter,sum_mul]
  simp only [Prod.mk.injEq,ite_and,← ite_sum_zero,sum_ite_eq',mem_univ,if_true]
  apply sum_congr rfl
  intro i _
  by_cases hi : Z i = b <;> simp [extendLaw,he,hi]

theorem extend_independent (hp : IsPMF p) (hk : ∀ x, IsPMF (k x)) (Z : Ω → β)
    (r : β → α → ℝ) (he : ∀ i, k i = r (Z i)) (Y : Ω → γ) :
    condMI Prod.fst (fun i => Y i.2) (fun i => Z i.2) (extendLaw p k) = 0 := by
  have hm := extend_pmf hp hk
  have h₁ := extend_prediction p hk Z r he
  have h₂ := extend_prediction p hk (fun i => (Y i,Z i)) (fun y => r y.2) he
  rw [condMI_eq_condH_sub_pair hm,h₁.cond hm,h₂.cond hm,sub_self]

omit [Fintype α] in
lemma push_by_test {Ξ : Type} [Fintype Ξ] (f : Ω → α) (m : Ω → ℝ) (g : Ξ → α) (q : Ξ → ℝ)
    (he : ∀ h : α → ℝ, ∑ x, m x * h (f x) = ∑ y, q y * h (g y)) :
    push f m = push g q := by
  funext z
  simpa only [push,sum_filter,mul_ite,mul_one,mul_zero] using he (fun a => if a = z then 1 else 0)

lemma law_by_test (f : Ω → α) (m : Ω → ℝ) (q : α → ℝ)
    (he : ∀ h : α → ℝ, ∑ x, m x * h (f x) = ∑ y, q y * h y) :
    push f m = q := by
  exact (push_by_test f m (fun x => x) q he).trans (FiniteInfo.push_id q)

end
end Solution.Coupling
