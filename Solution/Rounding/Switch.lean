import Solution.Rounding.Coding

/-!
# Comparison to one additional product

Give an additional cell a prescribed probability a. Assign a word to
it exactly when this improves its fitted log likelihood and its target
mass is positive. Optimality of the old partition bounds the gain even
for a fractional reassignment, by a binary cross entropy.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p q r : Words n α → ℝ}
variable {g : Words n α → Words n α} {u : Fin n → α → ℝ}

def weight {β : Type} (w : β → ℝ) (a : ℝ) : Option β → ℝ
  | none => a
  | some b => (1 - a) * w b

lemma weight_pmf {β : Type} [Fintype β] {w : β → ℝ} (hw : IsPMF w)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : IsPMF (weight w a) := by
  constructor
  · rintro (_|b)
    · exact ha
    · exact mul_nonneg (sub_nonneg.mpr ha') (hw.nonneg b)
  · rw [mass, Fintype.sum_option]
    simp [weight, ← mul_sum, one hw]

def models (p : Words n α → ℝ) (g : Words n α → Words n α)
    (u : Fin n → α → ℝ) : Option (Words n α) → Fin n → α → ℝ
  | none => u
  | some b => marg (slice p g b)

def toll (a : ℝ) := -2 * log a

lemma toll_le {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    toll (1 - a) ≤ 4 * a := by
  have hh := one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - a)
  have hi : (1 - a)⁻¹ ≤ 1 + 2 * a := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - a)]
    nlinarith
  unfold toll
  linarith

variable [Inhabited α]

lemma switch (hp : IsPMF p) (hg : Optimal p g) (hu : ∀ i, IsPMF (u i))
    (hr : ∀ x, 0 ≤ r x) (hs : AbsCont r (tensor u)) {w a : ℝ} (hw : 0 ≤ w)
    (hbound : ∀ x, r x ≤ w * p x) (ha : 0 < a) (ha' : a < 1) :
    ∑ x, r x * (log (tensor u x) - profile p g x) ≤
      toll a * (∑ x, r x) + toll (1 - a) * (w - ∑ x, r x) := by
  let L := profile p g
  let W := weight (push g p) a
  let U := models p g u
  let diff (x : Words n α) := log (tensor u x) - L x - toll a + toll (1 - a)
  let d (x : Words n α) := if r x ≠ 0 ∧ 0 < diff x then none else some (g x)
  let M (x : Words n α) := 2 * log (W (d x)) + log (tensor (U (d x)) x)
  have h₁ : IsPMF W := weight_pmf (isPMF_push hp) ha.le ha'.le
  have h₂ : ∀ b i, IsPMF (U b i) := by
    rintro (_|b) i
    · exact hu i
    · exact marg_pmf (slice_pmf hp g b) i
  have h₃ (x : Words n α) (hx : p x ≠ 0) : W (d x) ≠ 0 ∧ tensor (U (d x)) x ≠ 0 := by
    unfold d
    split
    · rename_i h
      exact ⟨ha.ne', mt (hs x) h.1⟩
    · obtain ⟨hw',hu'⟩ := profile_pos hp g hx
      exact ⟨mul_ne_zero (sub_pos.mpr ha').ne' hw', hu'⟩
  have h₄ : ∑ x, p x * M x ≤ ∑ x, p x * L x :=
    compare hp hg d h₁ U h₂ (fun x hx => (h₃ x hx).1) (fun x hx => (h₃ x hx).2)
  have he (x : Words n α) :
      r x * (log (tensor u x) - L x) ≤
        w * (p x * M x - p x * L x) + toll a * r x + toll (1-a) * (w * p x - r x) := by
    by_cases hx : p x = 0
    · have hz := le_antisymm (show r x ≤ 0 by simpa [hx] using hbound x) (hr x)
      simp [hx, hz]
    suffices r x * diff x ≤ w * p x * (M x - L x + toll (1 - a)) by
      unfold diff at this
      linarith only [this]
    by_cases hd : r x ≠ 0 ∧ 0 < diff x
    · have hm : M x - L x + toll (1 - a) = diff x := by
        simp only [M, d, if_pos hd, W, weight, U, models]
        unfold diff toll
        ring
      rw [hm]
      exact mul_le_mul_of_nonneg_right (hbound x) hd.2.le
    · have hm : M x - L x + toll (1 - a) = 0 := by
        simp only [M, d, if_neg hd, W, weight, U, models, L, profile, prodLaw,
          log_mul (sub_pos.mpr ha').ne' (profile_pos hp g hx).1, toll]
        ring
      rw [hm, mul_zero]
      by_cases hz : r x = 0
      · simp [hz]
      exact mul_nonpos_of_nonneg_of_nonpos (hr x) (not_lt.mp fun ht => hd ⟨hz,ht⟩)
  have ht := sum_le_sum (s := univ) fun x _ => he x
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, one hp] at ht
  change (∑ x, r x * (log (tensor u x) - L x)) ≤ _
  linarith only [ht, mul_le_mul_of_nonneg_left h₄ hw]

end
end Solution.Rounding
