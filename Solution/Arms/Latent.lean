import Solution.Arms.Conditional
import Solution.Arms.Silence
import Solution.Quadratic

/-!
# Stochastic half-deletion score

Every deletion leaves at least m positions from the two arms combined.
The binary entropy deficit controls every survivor at once.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

open Replicas

variable {n m : ℕ} (L : Layout n m)

lemma visible (D : DeletionSet n m) :
    m ≤ ((L.block true).1 ∩ (univ \ D.1)).card + ((L.block false).1 ∩ (univ \ D.1)).card := by
  have ht : Disjoint ((L.block true).1 ∩ D.1) ((L.block false).1 ∩ D.1) :=
    (L.disjoint true).mono inter_subset_left inter_subset_left
  have hh := card_le_card
    (show ((L.block true).1 ∩ D.1) ∪ ((L.block false).1 ∩ D.1) ⊆ D.1 from
      union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint ht,D.property] at hh
  have he (s : Finset (Fin n)) : s ∩ (univ \ D.1) = s \ D.1 := by ext; simp
  rw [he,he]
  have h₁ := card_inter_add_card_sdiff (L.block true).1 D.1
  have h₂ := card_inter_add_card_sdiff (L.block false).1 D.1
  rw [(L.block true).property] at h₁
  rw [(L.block false).property] at h₂
  omega

lemma view_limit (D : DeletionSet n m) :
    condH Prod.fst (view (univ \ D.1)) (latent L).joint ≤ 0.4358 := by
  rw [entropy_view,weight,weight,mix_scale]
  apply balanced_view (pow_nonneg L.pos.le _) (pow_nonneg L.pos.le _)
    (pow_le_one₀ L.pos.le L.small) (pow_le_one₀ L.pos.le L.small)
  rw [← pow_add,← L.pow]
  exact pow_le_pow_of_le_one L.pos.le L.small (visible L D)

lemma known :
    condH Prod.fst Prod.snd (latent L).joint = q := by
  have hh := entropy_view L univ
  have hv : view (n := n) univ = Prod.snd := by funext w i; simp [view,maskOn]
  rw [hv] at hh
  simp only [weight,inter_univ,(L.block true).property,(L.block false).property,L.pow,zero_price,equal_mix]
    at hh
  linarith only [hh]

lemma redundancy (D : DeletionSet n m) : cost (latent L) D ≤ 0.4358 - q := by
  rw [← full_cost,condMI_eq_condH_sub_pair (latent L).joint_isPMF]
  have ht : condH Prod.fst (fun w => (w.2,survivorBlockView D w.2)) (latent L).joint =
      condH Prod.fst Prod.snd (latent L).joint :=
    condH_eq_of_mutual_recode_condition (latent L).joint_isPMF Prod.fst Prod.snd _
      (fun x => (x,survivorBlockView D x)) Prod.fst (fun _ => rfl) (fun _ => rfl)
  rw [ht,known]
  exact sub_le_sub (view_limit L D) le_rfl

theorem cheap [Nonempty (DeletionSet n m)] (hm : 2 ≤ m) :
    deletionMaxTau (m := m) (law L) ≤ branchRate m (1-L.t) + 0.214396 := by
  have hb : BddBelow (Set.range fun W : NLatent (law L) => W.deletionMaxScore (m := m)) :=
    ⟨0,by rintro _ ⟨W,rfl⟩; exact W.deletionMaxScore_nonneg⟩
  apply (ciInf_le hb (latent L)).trans
  change conditionalTC (latent L) + worstFor m (latent L) ≤ _
  have h : conditionalTC (latent L) ≤ branchRate m (1-L.t) := by
    rw [conditionalTC,tc_prior,Fintype.sum_bool]
    change 1/2 * tc (branch L true) + 1/2 * tc (branch L false) ≤ _
    linarith only [conditional_bound L true hm,conditional_bound L false hm]
  have hr : worstFor m (latent L) ≤ 0.4358 - q :=
    sup'_le univ_nonempty _ fun D _ => redundancy L D
  unfold q at hr
  linarith only [h,hr]

end
end Solution.Arms
