import Solution.Arms.Crossing

/-!
# Success indicators inside disjoint blocks

Split a set into two parts. Its conditional total correlation is
the sum of the two smaller conditional total correlations plus
the conditional mutual information across the split. One can
retain a single indicator from each part in the last term.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section


variable {n : ℕ} {β : Type} [Fintype β] [DecidableEq β]
  {p : Cube n → ℝ} (g : Cube n → β)

def withinBlock (p : Cube n → ℝ) (g : Cube n → β) (S : Finset (Fin n)) :=
  (∑ i ∈ S, condH (coordinateView i) g p) - condH (maskOn S) g p

lemma within_nn (hp : IsPMF p) (S : Finset (Fin n)) : 0 ≤ withinBlock p g S :=
  sub_nonneg.mpr (Blocks.masked_subadditive hp (fun x => x) g S)

lemma masked_twice {T S : Finset (Fin n)} (h : T ⊆ S) (x : Cube n) :
    maskOn T (maskOn S x) = maskOn T x := by
  funext i
  by_cases hi : i ∈ T
  · simp [maskOn,hi,h hi]
  simp [maskOn,hi]

def hit (T : Finset (Fin n)) (x : Cube n) := decide (maskOn T x ≠ 0)

lemma project_hit {T S : Finset (Fin n)} (h : T ⊆ S) (x : Cube n) :
    hit T (maskOn S x) = hit T x := by rw [hit,masked_twice h,hit]

lemma split_entropy (hp : IsPMF p) {T S : Finset (Fin n)} (h : T ⊆ S) :
    condH (fun x => (maskOn T x,maskOn (S \ T) x)) g p = condH (maskOn S) g p := by
  apply condH_eq_of_mutual_recode_left hp (maskOn S) _ _
    (fun x => (maskOn T x,maskOn (S \ T) x))
    (fun z i => if i ∈ T then z.1 i else z.2 i)
  · intro x
    rw [masked_twice h,masked_twice sdiff_subset]
  intro x
  funext i
  by_cases hi : i ∈ T
  · simp [maskOn,hi,h hi]
  simp [maskOn,hi]

lemma split_charge (hp : IsPMF p) {T S U : Finset (Fin n)} (h : T ⊆ S)
    (hu : U ⊆ S \ T) :
    withinBlock p g T + withinBlock p g (S \ T) +
      condMI (hit T) (hit U) g p ≤ withinBlock p g S := by
  have h₁ := Replicas.process hp (hit T) (maskOn (S \ T)) g (hit U)
  simp_rw [project_hit hu] at h₁
  have h₂ := Replicas.process hp (maskOn (S \ T)) (maskOn T) g (hit T)
  simp_rw [project_hit (Subset.refl T)] at h₂
  rw [condMI_comm hp,condMI_comm hp _ (maskOn T)] at h₂
  have hc := split_entropy g hp h
  rw [Rounding.chain hp] at hc
  rw [condMI_eq_condH_sub_pair hp (maskOn T)] at h₂
  unfold withinBlock
  have hs := sum_sdiff h (f := fun i => condH (coordinateView i) g p)
  linarith only [hs,h₁,h₂,hc]

variable {m : ℕ} (L : Layout n m)

def insideCost (L : Layout n m) (g : Cube n → β) (b : Bool) (T : Finset (Fin n)) :=
  condMI (hit T) (hit ((L.block b).1 \ T)) g (law L)

lemma inner_charge {S T : Finset (Fin n)} {b : Bool} (h : (L.block b).1 ⊆ S)
    (ht : T ⊆ (L.block b).1) : insideCost L g b T ≤ withinBlock (law L) g S := by
  have hp := law_pmf L
  have hs : (L.block b).1 \ T ⊆ S \ T :=
    fun i hi => mem_sdiff.mpr ⟨h (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
  exact (le_add_of_nonneg_left (add_nonneg (within_nn g hp T)
    (within_nn g hp (S \ T)))).trans (split_charge g hp (ht.trans h) hs)

lemma three_charges (b : Bool) {T U : Finset (Fin n)} (ht : T ⊆ (L.block b).1)
    (hu : U ⊆ (L.block (!b)).1) :
    insideCost L g b T + insideCost L g (!b) U + condMI (mark L b) (mark L (!b)) g (law L) ≤
      nCondTC (fun i => coordinateView i) (law L) g := by
  have hs : (L.block (!b)).1 ⊆ univ \ (L.block b).1 := fun i hi =>
    mem_sdiff.mpr ⟨mem_univ _,fun hj => disjoint_left.mp (L.disjoint b) hj hi⟩
  apply (add_le_add_left (add_le_add (inner_charge g L (Subset.refl _) ht)
    (inner_charge g L hs hu)) _).trans
  have h := split_charge g (law_pmf L) (subset_univ (L.block b).1) hs
  have hid : (maskOn univ : Cube n → Cube n) = fun x => x := by funext x i; simp [maskOn]
  unfold withinBlock at h
  rw [hid] at h
  exact h

end
end Solution.Arms
