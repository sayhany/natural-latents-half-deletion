import stoch_to_det.NVarAllDeletion

/-!
# A direct posterior replica bound for one deletion

Let A and B be independent draws from the latent posterior given X.
Expand I(B;X|A) using dual total correlation before and after conditioning
on B. The difference of the remaining coordinate entropies is bounded by
the original deletion costs, since A and B are independent given X.
No optimality assumption on the latent is needed.
-/

namespace Solution.Replicas
open stoch_to_det FiniteInfo Finset
noncomputable section

section Entropies

variable {Ω α β γ δ : Type} [Fintype Ω]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  {m : Ω → ℝ}

/-- A and B are independent given the full observation (Y,Z). The extra
drop in the entropy of Y on adjoining B cannot increase when A is known. -/
lemma drop_le (hm : IsPMF m) (A : Ω → α) (B : Ω → β) (Y : Ω → γ) (Z : Ω → δ)
    (hi : condMI B A (fun w => (Y w, Z w)) m = 0) :
    condH Y (fun w => (Z w, A w)) m - condH Y (fun w => (Z w, B w, A w)) m ≤
      condMI B Y Z m := by
  have hz : condMI B A (fun w => (Z w, Y w)) m = 0 :=
    (condMI_equiv_cond hm B A (fun w => (Y w, Z w)) (Equiv.prodComm _ _)).trans hi
  have hrec : condMI B (fun w => (A w, Y w)) Z m =
      condMI B (fun w => (Y w, A w)) Z m :=
    condMI_comp_right_eq_of_injective hm B (fun w => (Y w, A w)) Z
      (Equiv.prodComm _ _) (Equiv.prodComm _ _).injective
  rw [condMI_pair_right hm, condMI_pair_right hm, hz, add_zero] at hrec
  have hperm : condH Y (fun w => (B w, Z w, A w)) m =
      condH Y (fun w => (Z w, B w, A w)) m :=
    condH_eq_of_mutual_recode_condition hm Y _ _
      (fun z => (z.2.1, z.1, z.2.2)) (fun z => (z.2.1, z.1, z.2.2))
      (fun _ => rfl) (fun _ => rfl)
  rw [← hperm, ← condMI_eq_condH_sub_pair hm, condMI_comm hm Y B]
  exact le_trans (le_add_of_nonneg_left (condMI_nonneg hm B A Z)) hrec.le

end Entropies

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Inhabited α]
  {p : (Fin n → α) → ℝ}

abbrev Source (n : ℕ) (α : Type) := Fin n → α

def conditionalTC (V : NLatent p) :=
  (∑ i, condH (fun w : V.ι × Source n α => w.2 i) Prod.fst V.joint) -
    condH Prod.snd Prod.fst V.joint

def cost {m : ℕ} (V : NLatent p) (D : DeletionSet n m) :=
  condMI Prod.fst (fun w => deletedBlockView D w.2) (fun w => survivorBlockView D w.2) V.joint

def worstFor (m : ℕ) [Nonempty (DeletionSet n m)] (V : NLatent p) :=
  univ.sup' univ_nonempty (cost (m := m) V)

abbrev worst [Nonempty (DeletionSet n 1)] (V : NLatent p) := worstFor 1 V

lemma coord_le [Nonempty (DeletionSet n 1)] (V : NLatent p) (i : Fin n) :
    condMI Prod.fst (fun w : V.ι × Source n α => w.2 i)
      (fun w => maskDelete i w.2) V.joint ≤ worst V := by
  let D : DeletionSet n 1 := ⟨{i}, card_singleton _⟩
  exact (V.coordinateRedundancy_le_deletion i D (by simp [D])).trans
    (le_sup' (cost V) (mem_univ D))

/-- The cost of a posterior replica is at most (n-1) times conditional
total correlation plus n times the maximum single deletion cost. -/
theorem defect_le [Nonempty (DeletionSet n 1)] (hn : 1 ≤ n) (V : NLatent p) :
    V.replicaDefect ≤ (n - 1 : ℝ) * conditionalTC V + n * worst V := by
  let R := V.replicaLaw
  let A := fun w : (V.ι × V.ι) × Source n α => w.1.1
  let B := fun w : (V.ι × V.ι) × Source n α => w.1.2
  let X := fun w : (V.ι × V.ι) × Source n α => w.2
  let Y := fun (i : Fin n) w => X w i
  let Z := fun (i : Fin n) w => maskDelete i (X w)
  have hr : IsPMF R := V.replicaLaw_isPMF
  have h₁ : condH X A R - (∑ i, condH (Y i) (fun w => (Z i w, A w)) R)
      ≤ (n - 1 : ℝ) * conditionalTC V := by
    have h := coordinate_latent_condDTC_le_n_minus_one_mul_condTC hn V
    unfold conditionalTC
    rw [← V.push_replica_first_source] at h ⊢
    simp_rw [condH_push_source] at h ⊢
    exact h
  have h₂ : 0 ≤ condH X (fun w => (B w, A w)) R -
      ∑ i, condH (Y i) (fun w => (Z i w, B w, A w)) R :=
    coordinate_condDTC_nonneg hr X _
  have he (i : Fin n) :
      condH (Y i) (fun w => (Z i w, A w)) R -
      condH (Y i) (fun w => (Z i w, B w, A w)) R ≤ worst V := by
    have hi : condMI B A (fun w => (Y i w, Z i w)) R = 0 := by
      have h := condMI_comp_cond_eq_of_injective hr B A X
        (fun x : Source n α => (x i, maskDelete i x)) (coordinate_pair_injective i)
      exact h.trans ((condMI_comm hr B A X).trans V.replica_markov)
    apply (drop_le hr A B (Y i) (Z i) hi).trans
    have h := coord_le V i
    rw [← V.push_replica_second_source, condMI_push_source] at h
    exact h
  have hs := sum_le_sum (s := univ) fun i _ => he i
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change condMI B X A R ≤ _
  rw [condMI_comm hr, condMI_eq_condH_sub_pair hr]
  linarith only [hs, h₁, h₂]

theorem defect_le_score [Nonempty (DeletionSet n 1)] (hn : 1 ≤ n) (V : NLatent p) :
    V.replicaDefect ≤ (n : ℝ) * V.deletionMaxScore (m := 1) := by
  have ht : 0 ≤ conditionalTC V := V.deletionConditionalTC_nonneg
  change _ ≤ n * (conditionalTC V + worst V)
  linarith only [defect_le hn V, ht]

end
end Solution.Replicas
