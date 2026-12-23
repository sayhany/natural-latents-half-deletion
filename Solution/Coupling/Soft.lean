import Solution.Coupling.Experiment
import Solution.Coupling.Clipped

/-!
# Loss and leakage of the clipped stochastic label
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Replicas
noncomputable section

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ} (V : NLatent p)
variable (g : Plan V)

lemma test_markov :
    condMI (B V) (fun w => (A V w,D V w,C V w)) (X V) (experiment V g) = 0 := by
  have h₁ : condMI (B V) (fun w => (A V w,D V w)) (X V) (experiment V g) = 0 := by
    have ht := extend_independent V.replicaLaw_isPMF (k := thirdDraw V)
      (fun u => draw_pmf V u.2) Prod.snd (draw V) (fun _ => rfl) Prod.fst
    change condMI Prod.fst (fun i => i.2.1) (fun i => i.2.2) (three V) = 0 at ht
    have he : push Prod.snd (experiment V g) = three V :=
      extend_snd (three V) (k := toss V g) (fun _ => coin_pmf V g _ _)
    rw [← he,condMI_push_source] at ht
    exact ht
  have h₂ : condMI (C V) (B V) (fun w => (X V w,A V w,D V w)) (experiment V g) = 0 :=
    extend_independent (three_pmf V) (k := toss V g) (fun _ => coin_pmf V g _ _)
      (fun u => (u.2.2,u.2.1)) (fun z => coin V g z.2.1 z.2.2) (fun _ => rfl) Prod.fst
  have he := condMI_comp_right_eq_of_injective (experiment_pmf V g) (B V)
    (fun i => ((A V i,D V i),C V i)) (X V) (Equiv.prodAssoc _ _ _)
    (Equiv.prodAssoc _ _ _).injective
  rw [condMI_pair_right (experiment_pmf V g) (B V) (fun i => (A V i,D V i)) (C V),
    h₁,condMI_comm (experiment_pmf V g) (B V) (C V),h₂,add_zero] at he
  exact he

lemma label_markov :
    condMI (C V) (fun i => (B V i,X V i)) (fun i => (A V i,D V i)) (experiment V g) = 0 :=
  extend_independent (three_pmf V) (k := toss V g) (fun _ => coin_pmf V g _ _)
    (fun u => u.2.1) (fun z => coin V g z.1 z.2) (fun _ => rfl) (fun u => (u.1,u.2.2))

lemma pair_information {U W : Space V → V.ι}
    (he : push (fun i => ((U i,W i),X V i)) (experiment V g) = V.replicaLaw) :
    condMI W (X V) U (experiment V g) = V.replicaDefect := by
  rw [NLatent.replicaDefect,← he,condMI_push_source]
  rfl

lemma reverse_pair {U W : Space V → V.ι}
    (he : push (fun i => ((U i,W i),X V i)) (experiment V g) = V.replicaLaw) :
    push (fun i => ((W i,U i),X V i)) (experiment V g) = V.replicaLaw := by
  have h := push_comp_equiv_eq_of_invariant V.replicaLaw V.replicaSwap
    V.replicaLaw_swap_equiv (fun i => i)
  rw [FiniteInfo.push_id] at h
  refine Eq.trans ?_ h
  rw [← he,push_push]; rfl

def leak := condMI (C V) (X V) (B V) (experiment V g)

variable (U : Space V → V.ι)

def loss := condMI U (X V) (C V) (experiment V g)
def side := condMI (C V) (X V) U (experiment V g)

structure Selected : Prop where
  law : push (fun w => (U w,X V w)) (experiment V g) = V.joint
  low : 0 ≤ side V g U
  high : side V g U ≤ V.replicaDefect
  cost : loss V g U + side V g U ≤ V.replicaDefect + meanCost V g / Real.log 2
  observe : leak V g ≤ V.replicaDefect + side V g U

lemma selection (W : Space V → V.ι)
    (h₁ : push (fun i => ((U i,W i),X V i)) (experiment V g) = V.replicaLaw)
    (h₂ : push (fun i => ((U i,B V i),X V i)) (experiment V g) = V.replicaLaw)
    (hb : condMI (B V) (fun i => (U i,C V i)) (X V) (experiment V g) = 0)
    (hc : condMI (C V) (X V) (fun i => (U i,W i)) (experiment V g) = 0)
    (hi : condMI U W (C V) (experiment V g) ≤ meanCost V g / Real.log 2)
    (hs : side V g U ≤ side V g W) : Selected V g U := by
  have hp := experiment_pmf V g
  constructor
  · rw [← V.push_replica_first_source,← h₁,push_push]
    rfl
  · exact condMI_nonneg hp _ _ _
  · exact (producer_leak hp _ _ _ _ hc).trans_eq (pair_information V g h₁)
  · have ht := producer_bound hp (X V) U W (C V) hc
    rw [pair_information V g (reverse_pair V g h₁)] at ht
    unfold side at hs
    unfold loss side
    linarith only [ht,hi,hs]
  · have ht := observer_leak hp _ _ _ _ hb
    rw [pair_information V g (reverse_pair V g h₂)] at ht
    exact ht

/-- Use the member of the pair with less residual information in C. -/
theorem select_sample : ∃ U, Selected V g U := by
  have hp := experiment_pmf V g
  have hc : condMI (C V) (X V) (fun i => (A V i,D V i)) (experiment V g) = 0 :=
    le_antisymm ((process hp (C V) (fun i => (B V i,X V i))
      (fun i => (A V i,D V i)) Prod.snd).trans_eq (label_markov V g))
      (condMI_nonneg hp _ _ _)
  have hi : condMI (D V) (A V) (C V) (experiment V g) ≤ meanCost V g / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos one_lt_two),mul_comm]
    exact conditional_information V g hp (A V) (D V) (C V) (marginal_DAC V g)
  have hb {ι : Type} [Fintype ι] [DecidableEq ι] (f : V.ι × V.ι × Label V → ι) :
      condMI (B V) (fun i => f (A V i,D V i,C V i)) (X V) (experiment V g) = 0 :=
    le_antisymm ((process hp (B V) (fun i => (A V i,D V i,C V i)) (X V) f).trans_eq
      (test_markov V g)) (condMI_nonneg hp _ _ _)
  rcases le_total (side V g (A V)) (side V g (D V)) with hs|hs
  · exact ⟨A V,selection V g _ _ (marginal_AD V g) (marginal_AB V g)
      (hb (fun z => (z.1,z.2.2))) hc ((condMI_comm hp _ _ _).trans_le hi) hs⟩
  exact ⟨D V,selection V g _ _ (reverse_pair V g (marginal_AD V g)) (marginal_DB V g)
    (hb (fun z => z.2)) ((cond_swap hp _ _ _ _).trans hc) hi hs⟩

end
end Solution.Coupling
