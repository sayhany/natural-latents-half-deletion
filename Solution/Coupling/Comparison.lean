import Solution.Coupling.Scoring
import Solution.Rounding.Slices

/-!
# Conditional information from a comparison measure

Compare the triple to a measure in which Y and A are independent
given C. The masses on (A,C) need not be normalized. The divergence
of these masses is nonnegative and can be subtracted from the
divergence of the whole triple.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Real
open Rounding (δ)
noncomputable section

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] {p : Ω → ℝ}

lemma measured_divergence (hp : IsPMF p) (f : Ω → α) (q : α → ℝ) :
    (∑ a, δ (push f p a) (q a)) =
      (∑ i, p i * (log (push f p (f i)) - log (q (f i)))) - 1 + ∑ a, q a := by
  simp only [Rounding.δ,sum_add_distrib,sum_sub_distrib,one (isPMF_push hp),
    sum_push_mul f p (fun a => log (push f p a) - log (q a))]

lemma comparison (hp : IsPMF p) (Y : Ω → α) (A : Ω → β) (C : Ω → γ)
    (u : β × γ → ℝ) (r : γ → α → ℝ) (hu : ∀ z, 0 ≤ u z) (hr : ∀ c, IsPMF (r c))
    (h : ∀ i, p i ≠ 0 → 0 < u (A i,C i) * r (C i) (Y i)) :
    log 2 * condMI Y A C p ≤
      ∑ z : α × β × γ, δ (push (fun w => (Y w,A w,C w)) p z) (u z.2 * r z.2.2 z.1) := by
  let Z := fun i => (A i,C i)
  let f := fun i => (Y i,Z i)
  let q : α × β × γ → ℝ := fun z => u z.2 * r z.2.2 z.1
  have h₂ : 0 < log 2 := log_pos one_lt_two
  have hs (i) (hi : p i ≠ 0) : 0 < u (Z i) ∧ 0 < r (C i) (Y i) := by
    have ht := h i hi
    exact ⟨pos_of_mul_pos_left ht ((hr _).nonneg _),pos_of_mul_pos_right ht (hu _)⟩
  have hz : IsPMF (push Z p) := isPMF_push hp
  have hn : 0 ≤ ∑ z, δ (push Z p z) (u z) := by
    apply sum_nonneg
    intro z _
    apply Rounding.δ_nonneg (hz.nonneg _) (hu _)
    intro hu'
    apply sum_eq_zero
    intro i hi
    by_contra hi'
    have := (hs i hi').1
    rw [(mem_filter.mp hi).2,hu'] at this
    exact lt_irrefl _ this
  have he : ∑ z, q z = ∑ z, u z := by
    rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro z _
    simp only [q,← mul_sum,one (hr _),mul_one]
  have ht := upper_score hp Y C r hr (fun i hi => (hs i hi).2.ne')
  rw [condMI_eq_condH_sub_pair hp]
  change log 2 * (condH Y C p - (Hvar f p - Hvar Z p)) ≤ ∑ z, δ (push f p z) (q z)
  rw [score_eq hp f,score_eq hp Z]
  apply (mul_le_mul_of_nonneg_left (sub_le_sub ht le_rfl) h₂.le).trans
  apply le_trans _ (sub_le_self _ hn)
  rw [measured_divergence hp f,measured_divergence hp Z,he,add_sub_add_right_eq_sub,
    sub_sub_sub_cancel_right]
  simp only [← sum_neg_distrib,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : p i = 0
  · simp [hi]
  have hq : log (q (f i)) = log (u (Z i)) + log (r (C i) (Y i)) :=
    log_mul (hs i hi).1.ne' (hs i hi).2.ne'
  rw [hq]
  simp only [lg_eq_log_div]
  apply le_of_eq
  field_simp
  ring

end
end Solution.Coupling
