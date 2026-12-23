import Solution.Coupling.Scoring
import Solution.Quadratic

/-!
# Information bounds for a code made from two posterior draws

A pair produces the label C. We can measure information loss against
either member of the pair. A separate independent draw B controls
the entropy of sampling the label.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Replicas
noncomputable section

variable {Ω α β γ δ : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  {p : Ω → ℝ}

lemma interchange (hp : IsPMF p) (Y : Ω → α) (U : Ω → β) (V : Ω → γ) (Z : Ω → δ) :
    condMI Y U Z p + condMI Y V (fun i => (Z i,U i)) p =
    condMI Y V Z p + condMI Y U (fun i => (Z i,V i)) p := by
  rw [← condMI_pair_right hp,← condMI_pair_right hp]
  exact (condMI_comp_right_eq_of_injective hp Y (fun i => (U i,V i)) Z
    (Equiv.prodComm _ _) (Equiv.prodComm _ _).injective).symm

lemma cond_swap (hp : IsPMF p) (Y : Ω → α) (U : Ω → β) (V : Ω → γ) (Z : Ω → δ) :
    condMI Y U (fun i => (V i,Z i)) p = condMI Y U (fun i => (Z i,V i)) p :=
  condMI_equiv_cond hp Y U (fun i => (Z i,V i)) (Equiv.prodComm _ _)

lemma independent_step (hp : IsPMF p) (Y : Ω → α) (U : Ω → β) (V : Ω → γ) (Z : Ω → δ)
    (h : condMI Y (fun i => (U i,V i)) Z p = 0) :
    condMI Y V (fun i => (Z i,U i)) p = 0 := by
  rw [condMI_pair_right hp] at h
  exact le_antisymm (by linarith only [h,condMI_nonneg hp Y U Z]) (condMI_nonneg hp _ _ _)

lemma independent_lift (hp : IsPMF p) (Y : Ω → α) (U : Ω → β) (V : Ω → γ) (Z : Ω → δ)
    (h : condMI Y V (fun i => (Z i,U i)) p = 0) :
    condMI Y U (fun i => (Z i,V i)) p ≤ condMI Y U Z p := by
  linarith only [h,interchange hp Y U V Z,condMI_nonneg hp Y V Z]

/-- Adding the label to the conditioning removes exactly its information
from the pair defect, since the pair generates the label. -/
lemma producer_bound (hp : IsPMF p) (X : Ω → α) (U W : Ω → β) (C : Ω → γ)
    (hc : condMI C X (fun i => (U i,W i)) p = 0) :
    condMI U X C p + condMI C X W p ≤ condMI U W C p + condMI U X W p := by
  have h₁ := interchange hp U X W C
  have h₂ := interchange hp X U C W
  rw [condMI_comm hp X U,cond_swap hp X C,condMI_comm hp X C,hc,
    condMI_comm hp X C,cond_swap hp X U,condMI_comm hp X U] at h₂
  linarith only [h₁,h₂,condMI_nonneg hp U W (fun i => (C i,X i))]

lemma producer_leak (hp : IsPMF p) (X : Ω → α) (U W : Ω → β) (C : Ω → γ)
    (hc : condMI C X (fun i => (U i,W i)) p = 0) :
    condMI C X U p ≤ condMI W X U p := by
  have h := interchange hp X W C U
  rw [condMI_comm hp X W,condMI_comm hp X C,hc,condMI_comm hp X C] at h
  linarith only [h,condMI_nonneg hp X W (fun i => (U i,C i))]

lemma observer_leak (hp : IsPMF p) (X : Ω → α) (U B : Ω → β) (C : Ω → γ)
    (hb : condMI B (fun i => (U i,C i)) X p = 0) :
    condMI C X B p ≤ condMI U X B p + condMI C X U p := by
  have h := interchange hp X C U B
  rw [condMI_comm hp X C,condMI_comm hp X U B,cond_swap hp X C B U,
    condMI_comm hp X C (fun i => (U i,B i))] at h
  have ht : condMI C X (fun i => (U i,B i)) p ≤ condMI C X U p := by
    apply independent_lift hp
    rw [condMI_comm hp,cond_swap hp]
    exact independent_step hp B U C X hb
  linarith only [h,ht,condMI_nonneg hp X U (fun i => (B i,C i))]

end
end Solution.Coupling
