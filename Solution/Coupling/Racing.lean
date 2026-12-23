import Solution.Coupling.Mismatch
import Solution.Coupling.Closure

/-!
# Fixing the seed under all conditional input laws at once

Use the same distribution of maps in each context B. The resulting
average conditional entropy is bounded by twice the information leaked
by the clipped label plus its mismatch probability.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset SharedRace
noncomputable section

variable {Ξ α β : Type} [Fintype Ξ] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma pair_MI (m : Ξ → ℝ) (f : Ξ → α) (g : Ξ → β) :
    MI f g m = MI Prod.fst Prod.snd (push (fun z => (f z,g z)) m) := by
  simp only [MI,Hvar,push_push,Function.comp_def]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ} (V : NLatent p)
variable (g : Plan V)

def resolved := extendLaw V.joint (fun z => channel V g z.2)

lemma resolved_eq : push (fun w => (C V w,B V w,X V w)) (experiment V g) = resolved V g :=
  channel_law V g

lemma resolved_pmf : IsPMF (resolved V g) :=
  extend_pmf V.joint_isPMF (fun z => channel_pmf V g z.2)

lemma fibre (a : V.ι) :
    push (fun z => (z.2.2,z.1)) (fun z => if z.2.1 = a then resolved V g z else 0) =
    fun z => V.prior a * posteriorJoint (V.comp a) (channel V g) z := by
  apply law_by_test
  intro f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm (f := fun z y =>
    V.prior a * posteriorJoint (V.comp a) (channel V g) (z,y) * f (z,y))]
  apply sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type,sum_eq_single a]
  · simp only [if_true,resolved,extendLaw,NLatent.joint,posteriorJoint,mul_assoc]
  · intro i _ hi
    simp [hi]
  · simp

lemma leak_mean :
    leak V g = ∑ a, V.prior a * MI Prod.fst Prod.snd
      (posteriorJoint (V.comp a) (channel V g)) := by
  have h : condMI (fun z => z.2.2) Prod.fst (fun z => z.2.1) (resolved V g) = leak V g := by
    rw [← resolved_eq,condMI_push_source,leak,condMI_comm (experiment_pmf V g)]
    rfl
  rw [← h,condMI_eq_sum_MI_fibers (resolved_pmf V g)]
  apply sum_congr rfl
  intro a _
  rw [pair_MI,fibre,MI_smul (posteriorJoint_isPMF (V.comp_isPMF a) (channel_pmf V g)).isFinMeas
    _ _ (V.prior_isPMF.nonneg _)]

omit [DecidableEq Ω] in
lemma mismatch_mean :
    ∑ a, V.prior a * categoricalMismatch (V.comp a) (channel V g) =
      categoricalMismatch p (channel V g) := by
  simp only [categoricalMismatch,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,V.mixture]

def expectedCost (r : (Ω → Label V) → ℝ) :=
  ∑ f, r f * condH (fun z => f z.2) Prod.fst V.joint

theorem choose_maps :
    ∃ r : (Ω → Label V) → ℝ, IsPMF r ∧ (∀ x, push (fun f => f x) r = channel V g x) ∧
      expectedCost V r ≤ 2 * leak V g + (separation V g + 2 * discrepancy V g) := by
  have : Nonempty V.ι := by
    by_contra! h
    have ht := one V.prior_isPMF
    simp at ht
  obtain ⟨r,hr,he,h⟩ := finite_race (channel_pmf V g)
  refine ⟨r,hr,he,?_⟩
  have ht := sum_le_sum (s := univ) fun a _ =>
    mul_le_mul_of_nonneg_left (h _ (V.comp_isPMF a)) (V.prior_isPMF.nonneg a)
  simp only [mul_add,mul_left_comm (V.prior _) (2:ℝ),sum_add_distrib,← mul_sum (a := (2:ℝ)),
    mismatch_mean,← leak_mean] at ht
  apply le_trans _ (add_le_add_right (mismatch_bound V g) (2 * leak V g))
  apply le_trans _ ht
  unfold expectedCost
  simp only [V.condH_view_prior,mul_sum]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun f _ => mul_left_comm _ _ _)

end
end Solution.Coupling
