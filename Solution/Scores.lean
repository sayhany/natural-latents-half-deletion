import Solution.Signal
import stoch_to_det.NVarAllDeletion

/-!
# Relating the binary channels to the one-deletion scores

A branch has independent coordinates. Thus the uncertainty in the deleted
coordinate on either branch is at least its nearly maximal binary entropy.
This both bounds the stochastic score and limits what a cheap hard code can
reveal about any single coordinate.
-/

namespace Solution.Signals
open stoch_to_det Finset
noncomputable section

variable {n : ℕ} {p : Cube n → ℝ}

def dropOne (i : Fin n) : DeletionSet n 1 := ⟨{i}, card_singleton i⟩

abbrev rest (D : DeletionSet n 1) : Cube n → Cube n := survivorBlockView D

def missing (p : Cube n → ℝ) (D : DeletionSet n 1) := H p - Hvar (rest D) p

lemma H_inj {α : Type} [Fintype α] [DecidableEq α]
    (hp : IsPMF p) {f : Cube n → α} (hf : Function.Injective f) : Hvar f p = H p := by
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  have h := Hvar_eq_of_leftInverse hp (Equiv.refl _) f g hg
  exact h.trans (H_push_equiv (Equiv.refl _) p hp)

lemma rest_inj (i : Fin n) :
    Function.Injective (fun x : Cube n => (coordinateView i x, rest (dropOne i) x)) := by
  intro x y h
  funext j
  by_cases hj : j = i
  · subst j
    exact congrArg Prod.fst h
  · simpa [rest, survivorBlockView, maskOn, dropOne, hj] using
      congrFun (congrArg Prod.snd h) j

lemma rest_entropy (hp : IsPMF p) (i : Fin n) :
    Hvar (rest (dropOne i)) p + H (marg p i) ≤ ∑ j, H (marg p j) := by
  let f := fun (j : Fin n) (x : Cube n) => rest (dropOne i) x j
  have h := Hvar_tupleView_le_sum (κ := fun _ => Bit) hp f
  change Hvar (rest (dropOne i)) p ≤ ∑ j, Hvar (f j) p at h
  suffices (∑ j, Hvar (f j) p) + H (marg p i) ≤ ∑ j, H (marg p j) by linarith
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => H (marg p j)) (mem_univ i)]
  have hzero : Hvar (f i) p ≤ 0 := by
    let u : Cube n → Unit := fun _ => ()
    let v : Unit → Bit := fun _ => default
    have he : f i = v ∘ u := by
      funext x
      simp [f, rest, survivorBlockView, maskOn, dropOne, u, v]
    rw [he]
    apply (Hvar_comp_le hp u v).trans
    simpa [lg, Hvar] using (H_le_card (isPMF_push (f := u) hp))
  apply add_le_add_left
  apply (add_le_of_nonpos_right hzero).trans
  apply sum_le_sum
  intro j hj
  have hji := (mem_erase.mp hj).1
  have he : f j = coordinateView j := by
    funext x
    simp [f, rest, survivorBlockView, maskOn, dropOne, hji, coordinateView]
  rw [he]
  exact le_rfl

lemma exists_drop (D : DeletionSet n 1) : ∃ i, D = dropOne i := by
  obtain ⟨i, hi⟩ := card_eq_one.mp D.2
  exact ⟨i, Subtype.ext hi⟩

lemma missing_le_one (hp : IsPMF p) (D : DeletionSet n 1) : missing p D ≤ 1 := by
  obtain ⟨i, rfl⟩ := exists_drop D
  have h := MI_nonneg hp (coordinateView i) (rest (dropOne i))
  unfold MI at h
  rw [H_inj hp (rest_inj i)] at h
  change 0 ≤ H (marg p i) + Hvar (rest (dropOne i)) p - H p at h
  unfold missing
  linarith [bit_H_le (marg_pmf hp i)]

lemma missing_branch (D : DeletionSet n 1) (s : ℝ) :
    1 - 73/100 * s ^ 2 ≤ missing (branch n s) D := by
  obtain ⟨i, rfl⟩ := exists_drop D
  have h := rest_entropy (branch_pmf n s) i
  have ht : tc (branch n s) = 0 := tc_tensor (fun _ => coin_pmf s)
  have hm : marg (branch n s) i = coin s := marg_tensor (fun _ => coin_pmf s) i
  unfold tc at ht
  unfold missing
  linarith [show 1 - 73/100 * s ^ 2 ≤ H (marg (branch n s) i) by rw [hm]; exact coin_entropy s]

lemma deletion_info (V : NLatent p) (D : DeletionSet n 1) :
    condMI (fun w : V.ι × Cube n => w.1) (fun w => deletedBlockView D w.2)
        (fun w => rest D w.2) V.joint =
      missing p D - ∑ v, V.prior v * missing (V.comp v) D := by
  let f : Fin 1 → Cube n → Cube n := fun _ => deletedBlockView D
  let g : Fin 1 → Cube n → Cube n := fun _ => rest D
  have h := V.condMI_view (f := f) (g := g) 0
  have hcond {r : Cube n → ℝ} (hr : IsPMF r) : condH (f 0) (g 0) r = missing r D := by
    unfold condH
    rw [H_inj hr (deleted_survivor_injective D)]
    rfl
  have hp : IsPMF p := V.push_snd_joint ▸ isPMF_push (f := Prod.snd) V.joint_isPMF
  rw [hcond hp] at h
  simp_rw [fun v => hcond (V.comp_isPMF v)] at h
  exact h

lemma tc_prior (V : NLatent p) :
    (∑ i, condH (fun w : V.ι × Cube n => w.2 i) (fun w => w.1) V.joint) -
        condH (fun w : V.ι × Cube n => w.2) (fun w => w.1) V.joint =
      ∑ v, V.prior v * tc (V.comp v) := by
  have h (i : Fin n) := V.condH_view_prior (coordinateView i)
  have h' := V.condH_view_prior (fun x : Cube n => x)
  have hid (v : V.ι) : Hvar (fun x : Cube n => x) (V.comp v) = H (V.comp v) :=
    H_inj (V.comp_isPMF v) (fun _ _ hxy => hxy)
  simp_rw [hid] at h'
  change (∑ i, condH (fun w : V.ι × Cube n => coordinateView i w.2)
    (fun w => w.1) V.joint) - _ = _
  simp_rw [h]
  rw [h', sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  unfold tc
  rw [mul_sub, mul_sum]
  rfl

/-- The stochastic code is the one shared sign. -/
def signCode (n : ℕ) (s : ℝ) : NLatent (signal n s) where
  ι := Bool
  fin := inferInstance
  dec := inferInstance
  prior := fun _ => 1 / 2
  prior_isPMF := ⟨fun _ => by norm_num, by norm_num [mass]⟩
  comp := fun b => branch n (if b then s else -s)
  comp_isPMF := fun _ => branch_pmf n _
  mixture := by
    intro x
    simp [signal]
    ring

lemma branch_average (D : DeletionSet n 1) (s : ℝ) :
    1 - 73/100 * s ^ 2 ≤ ∑ v, (signCode n s).prior v * missing ((signCode n s).comp v) D := by
  change 1 - 73/100 * s ^ 2 ≤ ∑ v : Bool, 1/2 * missing (branch n (if v then s else -s)) D
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  linarith [missing_branch D s, missing_branch D (-s)]

lemma missing_signal (s : ℝ) (D : DeletionSet n 1) :
    1 - s ^ 2 ≤ missing (signal n s) D := by
  let V := signCode n s
  have h := condMI_nonneg V.joint_isPMF (fun w => w.1)
    (fun w => deletedBlockView D w.2) (fun w => rest D w.2)
  rw [deletion_info V D] at h
  linarith only [branch_average D s, sub_nonneg.mp h, sq_nonneg s]

lemma tau_le [Nonempty (DeletionSet n 1)] (s : ℝ) :
    deletionMaxTau (m := 1) (signal n s) ≤ 73/100 * s ^ 2 := by
  let V := signCode n s
  have ht (v : V.ι) : tc (V.comp v) = 0 := by
    have h (t : ℝ) : tc (branch n t) = 0 := tc_tensor (fun _ => coin_pmf t)
    dsimp only [V, signCode]
    apply h
  have hb : BddBelow (Set.range fun W : NLatent (signal n s) => W.deletionMaxScore (m := 1)) :=
    ⟨0, by rintro _ ⟨W, rfl⟩; exact W.deletionMaxScore_nonneg⟩
  apply (ciInf_le hb V).trans
  rw [NLatent.deletionMaxScore, tc_prior]
  simp only [ht, mul_zero, sum_const_zero, zero_add]
  apply sup'_le
  intro D _
  rw [deletion_info V D]
  have h : 1 - 73/100 * s ^ 2 ≤ ∑ v, V.prior v * missing (V.comp v) D := branch_average D s
  linarith [missing_le_one (signal_pmf n s) D]

lemma tau_le_T [Nonempty (DeletionSet n 1)] (hp : IsPMF p) :
    deletionMaxTau (m := 1) p ≤ deletionMaxT (m := 1) p := by
  rw [deletionMaxT, dif_pos hp]
  apply le_ciInf
  intro code
  have hb : BddBelow (Set.range fun W : NLatent p => W.deletionMaxScore (m := 1)) :=
    ⟨0, by rintro _ ⟨W, rfl⟩; exact W.deletionMaxScore_nonneg⟩
  apply (ciInf_le hb (NLatent.ofFunction hp code)).trans
  unfold NLatent.deletionMaxScore deletionMaxHardScore nCondTC
  rw [NLatent.ofFunction_joint_eq_push]
  let μ := push (fun x => (code x, x)) p
  change ((∑ i, condH (fun w => w.2 i) Prod.fst μ) - condH Prod.snd Prod.fst μ) +
    univ.sup' univ_nonempty (fun D : DeletionSet n 1 =>
      condMI Prod.fst (fun w => deletedBlockView D w.2)
        (fun w => survivorBlockView D w.2) μ) ≤ _
  unfold μ
  simp_rw [FiniteInfo.condH_push_source, FiniteInfo.condMI_push_source]
  apply add_le_add (le_refl _)
  apply sup'_le
  intro D hD
  apply le_trans _ (le_sup' (fun d => condH code (survivorBlockView d) p) hD)
  change condMI code (deletedBlockView D) (survivorBlockView D) p ≤ _
  rw [condMI_eq_condH_sub_pair hp]
  exact sub_le_self _ (FiniteInfo.condH_nonneg hp _ _)

end
end Solution.Signals
