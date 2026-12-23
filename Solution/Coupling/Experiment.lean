import Solution.Coupling.Clip
import Solution.Coupling.Extension

/-!
# Three posterior replicas and their randomized label

First sample A and D from the replica law. Then draw B from the
posterior given the word. Finally draw C using only A and D.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Replicas
noncomputable section

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ} (V : NLatent p)
variable (g : Plan V)

abbrev Three := V.ι × PairSpace V
abbrev Space := Label V × Three V

def thirdDraw (u : PairSpace V) := draw V u.2

def three := extendLaw V.replicaLaw (thirdDraw V)

def toss (u : Three V) := coin V g u.2.1.1 u.2.1.2

def experiment := extendLaw (three V) (toss V g)

def A (w : Space V) := w.2.2.1.1
def D (w : Space V) := w.2.2.1.2
def B (w : Space V) := w.2.1
def X (w : Space V) := w.2.2.2
def C (w : Space V) := w.1

lemma three_pmf : IsPMF (three V) :=
  extend_pmf V.replicaLaw_isPMF (fun u => draw_pmf V u.2)

lemma experiment_pmf : IsPMF (experiment V g) :=
  extend_pmf (three_pmf V) (fun _ => coin_pmf V g _ _)

lemma strip {β : Type} (f : Three V → β) [DecidableEq β] :
    push (fun w : Space V => f w.2) (experiment V g) = push f (three V) := by
  rw [← extend_snd (three V) (k := toss V g) (fun _ => coin_pmf V g _ _),push_push]
  rfl

lemma strip_third : push Prod.snd (three V) = V.replicaLaw :=
  extend_snd _ (fun u => draw_pmf V u.2)

lemma marginal_AD :
    push (fun w => ((A V w,D V w),X V w)) (experiment V g) = V.replicaLaw :=
  (strip V g Prod.snd).trans (strip_third V)

lemma three_formula (a d b : V.ι) (x : Ω) :
    three V (b,(a,d),x) = p x * draw V x a * draw V x d * draw V x b := by
  rw [three,extendLaw,thirdDraw,replica_eq,joint_draw]

def swapBD : Three V ≃ Three V :=
  ⟨fun u => (u.2.1.2,(u.2.1.1,u.1),u.2.2),
    fun u => (u.2.1.2,(u.2.1.1,u.1),u.2.2),fun _ => rfl,fun _ => rfl⟩

def cycle : Three V ≃ Three V :=
  ⟨fun u => (u.2.1.1,(u.2.1.2,u.1),u.2.2),
    fun u => (u.2.1.2,(u.1,u.2.1.1),u.2.2),fun _ => rfl,fun _ => rfl⟩

lemma marginal_AB :
    push (fun w => ((A V w,B V w),X V w)) (experiment V g) = V.replicaLaw := by
  have h (u) : three V (swapBD V u) = three V u := by
    rcases u with ⟨b,⟨a,d⟩,x⟩
    change three V (d,(a,b),x) = _
    rw [three_formula,three_formula]; ring
  exact (strip V g (Prod.snd ∘ swapBD V)).trans
    ((push_comp_equiv_eq_of_invariant _ (swapBD V) h Prod.snd).trans (strip_third V))

lemma marginal_DB :
    push (fun w => ((D V w,B V w),X V w)) (experiment V g) = V.replicaLaw := by
  have h (u) : three V (cycle V u) = three V u := by
    rcases u with ⟨b,⟨a,d⟩,x⟩
    change three V (a,(d,b),x) = _
    rw [three_formula,three_formula]; ring
  exact (strip V g (Prod.snd ∘ cycle V)).trans
    ((push_comp_equiv_eq_of_invariant _ (cycle V) h Prod.snd).trans (strip_third V))

lemma marginal_BX : push (fun w => (B V w,X V w)) (experiment V g) = V.joint := by
  rw [← V.push_replica_second_source,← marginal_AB V g,push_push]
  rfl

lemma marginal_X : push (X V) (experiment V g) = p := by
  refine Eq.trans ?_ V.push_snd_joint
  rw [← marginal_BX V g,push_push]
  rfl

lemma marginal_DAC (d a : V.ι) (c : Label V) :
    push (fun w => (D V w,A V w,C V w)) (experiment V g) (d,a,c) =
      edge V a d * coin V g a d c := by
  have ht := extend_prediction (three V) (k := toss V g)
    (fun _ => coin_pmf V g _ _) (fun u => (u.2.1.2,u.2.1.1))
    (fun z => coin V g z.2 z.1) (fun _ => rfl) c (d,a)
  have he : push (fun w => (D V w,A V w)) (experiment V g) =
      push (fun u : PairSpace V => (u.1.2,u.1.1)) V.replicaLaw := by
    rw [← marginal_AD V g,push_push]; rfl
  have h₁ : push (fun w => (D V w,A V w)) (experiment V g) (d,a) = edge V a d := by
    rw [he,row_replica V d a,V.push_replica_first_lift Prod.fst,V.push_fst_joint]
    rfl
  have h₂ : push (fun w => (D V w,A V w,C V w)) (experiment V g) (d,a,c) =
      push (fun w => (C V w,D V w,A V w)) (experiment V g) (c,d,a) := by
    simp only [push,sum_filter,Prod.mk.injEq,and_comm,and_left_comm,and_assoc]
  exact h₂.trans (ht.trans (congrArg (· * coin V g a d c) h₁))

end
end Solution.Coupling
