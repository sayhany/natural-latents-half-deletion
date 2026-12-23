import Solution.Arms.Latent
import Solution.BlockSelection

/-!
# Total correlation pays for the information across a cut

Each bit of the word belongs to one of the two complementary views.
Data processing lets us retain just two indicators, one for a
nonzero bit on either arm. Extra zero coordinates are harmless.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

variable {n m : ℕ} (L : Layout n m)
variable {β : Type} [Fintype β] [DecidableEq β] (g : Cube n → β)

lemma block_charge {p : Cube n → ℝ} (hp : IsPMF p) (D : DeletionSet n m) :
    condMI (deletedBlockView D) (survivorBlockView D) g p ≤
      nCondTC (fun i => coordinateView i) p g := by
  have hd := Blocks.masked_subadditive hp (fun x => x) g D.1
  have hs := Blocks.masked_subadditive hp (fun x => x) g (univ \ D.1)
  have hh := add_le_add hd hs
  rw [add_comm (∑ i ∈ D.1, condH (fun w => w i) g p),sum_sdiff (subset_univ D.1)] at hh
  have he := condH_comp_left_eq_of_injective hp (fun x => x) g _
    (deleted_survivor_injective D)
  rw [Rounding.chain hp] at he
  rw [condMI_eq_condH_sub_pair hp]
  unfold nCondTC
  change condH (deletedBlockView D) g p + condH (survivorBlockView D) g p ≤
    ∑ i, condH (coordinateView i) g p at hh
  linarith only [he,hh]

def mark (b : Bool) (x : Cube n) := decide (deletedBlockView (L.block b) x ≠ 0)

lemma mark_own {b : Bool} {x : Cube n} (hx : inside L b x) :
    mark L b x = decide (x ≠ 0) := by
  rw [mark,deletedBlockView,contained L hx (Subset.refl _)]

lemma mark_other {b : Bool} {x : Cube n} (hx : inside L b x) :
    mark L (!b) x = false := by
  simp [mark,deletedBlockView,silent L hx (L.disjoint b)]

lemma mark_remaining (b : Bool) (x : Cube n) :
    mark L (!b) (survivorBlockView (L.block b) x) = mark L (!b) x := by
  have he : deletedBlockView (L.block (!b)) (survivorBlockView (L.block b) x) =
      deletedBlockView (L.block (!b)) x := by
    funext i
    by_cases h : i ∈ (L.block (!b)).1
    · have h' : i ∉ (L.block b).1 := fun hh => disjoint_left.mp (L.disjoint b) hh h
      simp [deletedBlockView,survivorBlockView,maskOn,h,h']
    simp [deletedBlockView,maskOn,h]
  rw [mark,he,mark]

lemma crossing (b : Bool) :
    condMI (mark L b) (mark L (!b)) g (law L) ≤
      nCondTC (fun i => coordinateView i) (law L) g := by
  have hp := law_pmf L
  let D := L.block b
  apply le_trans _ (block_charge g hp D)
  have h₁ := Replicas.process hp (mark L b) (survivorBlockView D) g (mark L (!b))
  unfold D at h₁
  simp_rw [mark_remaining] at h₁
  apply h₁.trans
  rw [condMI_comm hp,condMI_comm hp (deletedBlockView D)]
  exact Replicas.process hp _ (deletedBlockView D) g (fun x => decide (x ≠ 0))

lemma one_side {x : Cube n} (hx : law L x ≠ 0) (b : Bool) :
    mark L b x = false ∨ mark L (!b) x = false := by
  obtain ⟨c,hc⟩ := support_law L hx
  have h := mark_other L hc
  cases b <;> cases c <;> simp_all

lemma neither (x : Cube n) (hx : law L x ≠ 0) (b : Bool) :
    (mark L b x = false ∧ mark L (!b) x = false) ↔ x = 0 := by
  obtain ⟨c,hc⟩ := support_law L hx
  have h₁ := mark_own L hc
  have h₂ := mark_other L hc
  cases b <;> cases c <;> simp_all

lemma dark (x : Cube n) (hx : law L x ≠ 0) (b : Bool) :
    survivorBlockView (L.block b) x = 0 ↔ mark L (!b) x = false := by
  obtain ⟨c,hc⟩ := support_law L hx
  by_cases h : c = b
  · subst c
    have hd : Disjoint (L.block b).1 (univ \ (L.block b).1) :=
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
    simp [survivorBlockView,silent L hc hd,mark_other L hc]
  have he : c = !b := by cases b <;> cases c <;> simp_all
  subst c
  have hs : (L.block (!b)).1 ⊆ univ \ (L.block b).1 := fun i hi =>
    mem_sdiff.mpr ⟨mem_univ i,fun ht => disjoint_left.mp (L.disjoint b) ht hi⟩
  simp [survivorBlockView,contained L hc hs,mark_own L hc]

end
end Solution.Arms
