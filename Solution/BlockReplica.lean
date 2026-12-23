import Solution.BlockSelection
import Solution.Replica

/-!
# Posterior replicas at any deletion budget

Draw A and B independently from the posterior given X. Write t for
TC(X | A), d for I(B; X | A), and r for the worst deletion cost.
Selection gives a survivor Z with n I(B; Z | A) ≤ (n − m)(t + d).
The remaining part of d is at most r by posterior independence.
Thus m(t + d) ≤ n(t + r).
-/

namespace Solution.Replicas
open stoch_to_det FiniteInfo Finset
noncomputable section

variable {n m : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Inhabited α]
  {p : Source n α → ℝ}

lemma block_chain {Ω β : Type} [Fintype Ω] [DecidableEq Ω] [Fintype β] [DecidableEq β]
    {q : Ω → ℝ} (hq : IsPMF q) (X : Ω → Source n α) (D : DeletionSet n m) (C : Ω → β) :
    condH (fun w => deletedBlockView D (X w)) (fun w => (survivorBlockView D (X w), C w)) q =
      condH X C q - condH (fun w => survivorBlockView D (X w)) C q := by
  rw [eq_sub_iff_add_eq, ← Rounding.chain hq]
  exact condH_comp_left_eq_of_injective hq X C
    (fun x => (deletedBlockView D x, survivorBlockView D x)) (deleted_survivor_injective D)

variable [Nonempty (DeletionSet n m)]

theorem scaled_defect (hm : m ≤ n) (V : NLatent p) :
    (m : ℝ) * (conditionalTC V + V.replicaDefect) ≤ n * V.deletionMaxScore (m := m) := by
  let R := V.replicaLaw
  let A := fun w : (V.ι × V.ι) × Source n α => w.1.1
  let B := fun w : (V.ι × V.ι) × Source n α => w.1.2
  let X := fun w : (V.ι × V.ι) × Source n α => w.2
  let C := fun w => (B w, A w)
  have hr : IsPMF R := V.replicaLaw_isPMF
  obtain ⟨D, hs⟩ := Blocks.survivor hr X A C hm
  let Y := fun w => deletedBlockView D (X w)
  let Z := fun w => survivorBlockView D (X w)
  have hi : condMI B A (fun w => (Y w, Z w)) R = 0 := by
    have h := condMI_comp_cond_eq_of_injective hr B A X
      (fun x => (deletedBlockView D x, survivorBlockView D x)) (deleted_survivor_injective D)
    exact h.trans ((condMI_comm hr B A X).trans V.replica_markov)
  have hz : condMI B Y Z R ≤ worstFor m V := by
    apply le_trans _ (le_sup' (cost V) (mem_univ D))
    unfold cost
    rw [← V.push_replica_second_source, condMI_push_source]
    exact le_rfl
  have hd : condH X A R - condH Z A R - (condH X C R - condH Z C R) ≤ worstFor m V := by
    rw [← block_chain hr X D A, ← block_chain hr X D C]
    exact (drop_le hr A B Y Z hi).trans hz
  have ht : conditionalTC V = (∑ i, condH (fun w => X w i) A R) - condH X A R := by
    unfold conditionalTC
    rw [← V.push_replica_first_source]
    simp_rw [condH_push_source]
    rfl
  have he : V.replicaDefect = condH X A R - condH X C R :=
    (condMI_comm hr B X A).trans (condMI_eq_condH_sub_pair hr X B A)
  change (n : ℝ) * (condH Z A R - condH Z C R) ≤ _ at hs
  change _ ≤ n * (conditionalTC V + worstFor m V)
  rw [ht, he]
  linarith only [hs, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)]

end
end Solution.Replicas
