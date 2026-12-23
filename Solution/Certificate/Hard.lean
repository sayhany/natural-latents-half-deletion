import Solution.Certificate.Prices

/-!
# Summing the price inequalities for a hard code
-/

namespace Solution.Certificate
open stoch_to_det FiniteInfo Finset Real
noncomputable section

open Signals
variable {n m k e : ℕ} {T : Table n m k e}

variable {β : Type} [Fintype β] [DecidableEq β] (h : Valid T)
variable (g : Cube n → β)

include h in
lemma coordinate (a : Fin n) :
    condH (coordinateView a) g T.law =
      (∑ z, cell (pm T.weights) (fiber (g ∘ T.word) z) (fun i => T.word i a)) -
        Hvar (g ∘ T.word) (pm T.weights) := by
  rw [Table.law,Table.source,condH,Hvar_push_source,Hvar_push_source,cell_sum (normalized h.positive)]
  congr 1
  exact Hvar_eq_of_mutual_recode (normalized h.positive) _ _ Prod.swap Prod.swap
    (fun _ => rfl) (fun _ => rfl)

lemma recovery (r : Fin e) :
    condH g (survivorBlockView (h.deletion r)) T.law =
      (∑ z, cell (pm T.weights) (fiber (g ∘ T.word) z) (T.obs r)) -
      Hvar (survivorBlockView (h.deletion r)) T.law := by
  have he (z : β) := cell_recode (pm T.weights) (fiber (g ∘ T.word) z) (T.obs r)
    (survivorBlockView (h.deletion r) ∘ T.word) (h.classes r)
  simp_rw [he]
  rw [condH,cell_sum (normalized h.positive)]
  congr 1
  exact Hvar_push_source T.word (fun x => (g x, survivorBlockView (h.deletion r) x)) (pm T.weights)

lemma balance (r : Fin e) :
    nCondTC (fun i => coordinateView i) T.law g +
        condH g (survivorBlockView (h.deletion r)) T.law =
      (∑ z, value T r (fiber (g ∘ T.word) z)) -
        (H T.law + Hvar (survivorBlockView (h.deletion r)) T.law) := by
  have he : condH (fun x => x) g T.law =
      H T.law - Hvar (g ∘ T.word) (pm T.weights) := by
    rw [condH,H_inj h.probability (fun _ _ hh => congrArg Prod.fst hh),Table.law,
      Table.source,Hvar_push_source]
  unfold nCondTC value
  simp only [coordinate h g,he,recovery h g,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum,cell_const (normalized h.positive)]
  rw [sum_comm (f := fun z a => cell (pm T.weights) (fiber (g ∘ T.word) z)
    (fun i => T.word i a))]
  ring

variable [Nonempty (DeletionSet n m)]

include h in
theorem hard (ht : ∀ s, checks T s) :
    (T.floor : ℝ) ≤ factor T.weights * deletionMaxT (m := m) T.law := by
  have hf := factor_pos h.positive
  rw [deletionMaxT,dif_pos h.probability,Real.mul_iInf_of_nonneg hf.le]
  apply le_ciInf
  intro f
  obtain ⟨r,hr,hz⟩ := choose_row ht (f ∘ T.word)
  have hp := floor_bound h r hr
  rw [← total_price (f ∘ T.word)] at hp
  have hc := hp.trans (sum_le_sum (fun z _ => cell_bound h _ r (hz z)))
  rw [← mul_sum] at hc
  have hs := le_sup' (fun D : DeletionSet n m => condH f (survivorBlockView D) T.law)
    (mem_univ (h.deletion r))
  unfold deletionMaxHardScore
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_right hs _) hf.le)
  rw [balance h f r]
  linarith only [hc]

end
end Solution.Certificate
