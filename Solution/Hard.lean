import Solution.Scores

/-!
# Entropy bookkeeping for an arbitrary deterministic partition

The posterior on a positive weight cell is pointwise either zero or a
fixed multiple of the original law. Its distance to a product and its
marginal entropy deficits will be charged separately to the hard score.
-/

namespace Solution.Signals
open stoch_to_det Finset
noncomputable section

variable {n : ℕ} {p : Cube n → ℝ} {δ : Type} [Fintype δ] [DecidableEq δ]

def IsCell (p r : Cube n → ℝ) : Prop :=
  ∃ a : ℝ, ∀ x, r x = 0 ∨ r x = a * p x

lemma isCell_ofFunction (hp : IsPMF p) (code : Cube n → δ)
    (v : (NLatent.ofFunction hp code).ι)
    (hv : (NLatent.ofFunction hp code).prior v ≠ 0) :
    IsCell p ((NLatent.ofFunction hp code).comp v) := by
  let V := NLatent.ofFunction hp code
  change V.prior v ≠ 0 at hv
  refine ⟨(V.prior v)⁻¹, fun x => ?_⟩
  by_cases hx : code x = v
  · right
    have he : V.prior v * V.comp v x = p x := by
      rw [← V.mixture x, sum_eq_single v]
      · intro w _ hw
        by_cases h : V.prior w = 0
        · rw [h, zero_mul]
        · have hw' : V.comp w x = 0 :=
            NLatent.ofFunction_comp_eq_zero_of_ne hp code h (hx ▸ Ne.symm hw)
          rw [hw', mul_zero]
      · simp
    rw [← he, inv_mul_cancel_left₀ hv]
  · exact Or.inl (NLatent.ofFunction_comp_eq_zero_of_ne hp code hv hx)

lemma hard_cond (hp : IsPMF p) (code : Cube n → δ)
    {α : Type} [Fintype α] [DecidableEq α] (f : Cube n → α) :
    condH f code p =
      ∑ v, (NLatent.ofFunction hp code).prior v *
        Hvar f ((NLatent.ofFunction hp code).comp v) := by
  rw [← NLatent.condH_view_prior, NLatent.ofFunction_joint_eq_push]
  change _ = condH (fun w : δ × Cube n => f w.2) (fun w => w.1)
    (push (fun x => (code x, x)) p)
  unfold condH Hvar
  rw [push_push, push_push]
  rfl

lemma hard_tc (hp : IsPMF p) (code : Cube n → δ) :
    nCondTC (fun i => coordinateView (alpha := Bit) i) p code =
      ∑ v, (NLatent.ofFunction hp code).prior v *
        tc ((NLatent.ofFunction hp code).comp v) := by
  let V := NLatent.ofFunction hp code
  have hid (v : V.ι) : Hvar (fun x : Cube n => x) (V.comp v) = H (V.comp v) :=
    H_inj (V.comp_isPMF v) (fun _ _ hxy => hxy)
  unfold nCondTC
  simp_rw [hard_cond hp code]
  rw [sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  unfold tc
  rw [mul_sub, mul_sum, hid]
  rfl

lemma recovery (hp : IsPMF p) (code : Cube n → δ) (i : Fin n) :
    missing p (dropOne i) ≤ condH (coordinateView i) code p + condH code (rest (dropOne i)) p := by
  let g := rest (dropOne i)
  have hj : Function.Injective (fun x => (coordinateView i x, g x, code x)) := by
    intro x y h
    have hh := Prod.mk.inj h
    exact rest_inj i (Prod.ext hh.1 (Prod.mk.inj hh.2).1)
  have hs : Hvar (fun x => (g x, code x)) p = Hvar (fun x => (code x, g x)) p := by
    exact Hvar_equiv hp (fun x => (code x, g x)) (Equiv.prodComm _ _)
  have hm := condMI_nonneg hp (coordinateView i) g code
  unfold condMI at hm
  rw [H_inj hp hj, hs] at hm
  change H p - Hvar g p ≤ condH (coordinateView i) code p + condH code g p
  unfold condH
  linarith

lemma mean_view (V : NLatent p) (f : Cube n → ℝ) :
    (∑ v, V.prior v * ∑ x, V.comp v x * f x) = ∑ x, p x * f x := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, V.mixture]

variable [Nonempty (DeletionSet n 1)]

lemma tc_budget (hp : IsPMF p) (code : Cube n → δ) :
    ∑ v, (NLatent.ofFunction hp code).prior v * tc ((NLatent.ofFunction hp code).comp v) ≤
      deletionMaxHardScore (m := 1) p code := by
  rw [← hard_tc hp code, deletionMaxHardScore]
  apply le_add_of_nonneg_right
  let D : DeletionSet n 1 := Classical.choice inferInstance
  exact (FiniteInfo.condH_nonneg hp code (rest D)).trans
    (le_sup' (fun d => condH code (rest d) p) (mem_univ D))

lemma recovery_budget (hp : IsPMF p) (code : Cube n → δ) (i : Fin n) :
    condH code (rest (dropOne i)) p ≤ deletionMaxHardScore (m := 1) p code := by
  rw [deletionMaxHardScore, hard_tc hp code]
  let V := NLatent.ofFunction hp code
  exact le_add_of_nonneg_of_le
    (sum_nonneg fun v _ => mul_nonneg (V.prior_isPMF.nonneg v) (tc_nonneg (V.comp_isPMF v)))
    (le_sup' (fun d => condH code (rest d) p) (mem_univ (dropOne i)))

lemma deficit_budget (s : ℝ) (code : Cube n → δ) :
    let V := NLatent.ofFunction (signal_pmf n s) code
    ∑ v, V.prior v * deficit (V.comp v) ≤
      n * (s ^ 2 + deletionMaxHardScore (m := 1) (signal n s) code) := by
  intro V
  have h (i : Fin n) : ∑ v, V.prior v * (1 - H (marg (V.comp v) i)) ≤
      s ^ 2 + deletionMaxHardScore (m := 1) (signal n s) code := by
    simp only [mul_sub, mul_one, sum_sub_distrib, mass_one V.prior_isPMF]
    change 1 - (∑ v, V.prior v * Hvar (coordinateView i) (V.comp v)) ≤ _
    rw [← hard_cond (signal_pmf n s) code]
    linarith [missing_signal s (dropOne i), recovery (signal_pmf n s) code i,
      recovery_budget (signal_pmf n s) code i]
  unfold deficit
  simp_rw [mul_sum]
  rw [sum_comm]
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => h i)

end
end Solution.Signals
