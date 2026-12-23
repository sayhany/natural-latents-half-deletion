import Solution.Arms.Split

/-!
# Restricting the within-block cost to selected words

Conditioning on a binary event can increase conditional total
correlation by at most the cost of that event. On the selected
part we may then average ordinary total correlations over the cells.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

variable {n m : ℕ} {β : Type} [Fintype β] [DecidableEq β]
  {p : Cube n → ℝ} (hp : IsPMF p) (g : Cube n → β)

include hp

lemma flag_cost (S : Finset (Fin n)) (Z : Cube n → Bool) :
    push Z p true * withinBlock (Rounding.slice p Z true) g S ≤
      withinBlock p g S + condH Z g p := by
  have he : withinBlock p (fun x => (g x,Z x)) S =
      ∑ b, push Z p b * withinBlock (Rounding.slice p Z b) g S := by
    simp only [withinBlock,Rounding.conditional_twice hp,mul_sub,mul_sum,sum_sub_distrib]
    rw [sum_comm]
  apply le_trans (single_le_sum (f := fun b =>
    push Z p b * withinBlock (Rounding.slice p Z b) g S)
    (fun b _ => mul_nonneg ((isPMF_push hp).nonneg b)
      (within_nn g (Rounding.slice_pmf hp Z b) _)) (mem_univ true))
  rw [← he,withinBlock,withinBlock]
  have hs (f : Cube n → Bit) : condH f (fun x => (g x,Z x)) p ≤ condH f g p :=
    (condH_equiv_cond hp f (fun x => (Z x,g x)) (Equiv.prodComm _ _)).le.trans
      (condH_pair_condition_le hp _ _ _)
  have h₁ := sum_le_sum (s := S) fun i _ => hs (coordinateView i)
  have h₂ := condMI_le_condH_left hp Z (maskOn S) g
  rw [condMI_comm hp,condMI_eq_condH_sub_pair hp,
    ← condH_equiv_cond hp (maskOn S) (fun x => (Z x,g x)) (Equiv.prodComm _ _)] at h₂
  change condH (maskOn S) g p - condH (maskOn S) (fun x => (g x,Z x)) p ≤ _ at h₂
  linarith only [h₁,h₂]

lemma block_cost (L : Layout n m) (b : Bool) (hs : ∀ x, p x ≠ 0 → inside L b x) :
    withinBlock p g (L.block b).1 =
      ∑ c, push g p c * tc (Rounding.slice p g c) := by
  have hm : condH (maskOn (L.block b).1) g p =
      ∑ c, push g p c * H (Rounding.slice p g c) := by
    rw [Rounding.conditional hp]
    apply sum_congr rfl
    intro c _
    by_cases hc : push g p c = 0
    · simp [hc]
    have he : Hvar (maskOn (L.block b).1) (Rounding.slice p g c) =
        Hvar (fun x => x) (Rounding.slice p g c) :=
      Rounding.agree_entropy fun x hx =>
        contained L (hs x (Rounding.slice_support hp hc hx).2) (Subset.refl _)
    rw [he,Hvar,push_id]
  have hi : (∑ i ∈ (L.block b).1, condH (coordinateView i) g p) =
      ∑ i, condH (coordinateView i) g p := by
    apply sum_subset (subset_univ _)
    intro i _ h
    have he : Hvar (fun x => (coordinateView i x,g x)) p =
        Hvar (fun x => ((0:Bit),g x)) p :=
      Rounding.agree_entropy (fun x hx => Prod.ext (hs x hx i h) rfl)
    rw [condH,he]
    exact sub_eq_zero.mpr (le_antisymm (Hvar_comp_le hp g (fun c => ((0:Bit),c)))
      (Hvar_comp_le hp (fun x => ((0:Bit),g x)) Prod.snd))
  rw [withinBlock,hi,hm]
  simp only [Rounding.conditional hp,tc,mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm]
  rfl

omit hp in
lemma flag_budget (L : Layout n m) (b : Bool) :
    withinBlock (law L) g (L.block b).1 + condMI (mark L b) (mark L (!b)) g (law L) ≤
      nCondTC (fun i => coordinateView i) (law L) g := by
  have hs : (L.block (!b)).1 ⊆ univ \ (L.block b).1 := fun i hi =>
    mem_sdiff.mpr ⟨mem_univ _,fun hj => disjoint_left.mp (L.disjoint b) hj hi⟩
  have h := split_charge g (law_pmf L) (subset_univ (L.block b).1) hs
  have hid : (maskOn univ : Cube n → Cube n) = fun x => x := by funext x i; simp [maskOn]
  refine le_trans (add_le_add_left (le_add_of_nonneg_right (within_nn g (law_pmf L)
    (univ \ (L.block b).1))) _) ?_
  unfold withinBlock at h
  rw [hid] at h
  exact h

end
end Solution.Arms
