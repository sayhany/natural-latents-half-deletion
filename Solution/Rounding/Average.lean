import Solution.Rounding.Core

/-!
# Averaging estimates over a finite mixture
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

section Convexity

variable {ι : Type} [Fintype ι] {w : ι → ℝ}

lemma exists_active (hw : IsPMF w) : ∃ i, w i ≠ 0 := by
  by_contra! h
  have he := one hw
  simp [h] at he

lemma exists_le_mean (hw : IsPMF w) (f : ι → ℝ) :
    ∃ i, w i ≠ 0 ∧ f i ≤ ∑ j, w j * f j := by
  let m := ∑ j, w j * f j
  by_contra! h
  obtain ⟨i, hi⟩ := exists_active hw
  have he : ∑ j, w j * m < ∑ j, w j * f j := by
    apply sum_lt_sum
    · intro j _
      by_cases hj : w j = 0
      · simp [hj]
      exact mul_le_mul_of_nonneg_left (h j hj).le (hw.nonneg j)
    · exact ⟨i, mem_univ i, mul_lt_mul_of_pos_left (h i hi)
        ((hw.nonneg i).lt_of_ne (Ne.symm hi))⟩
  rw [← sum_mul, one hw, one_mul] at he
  exact (lt_irrefl m) he

lemma sqrt_mean (hw : IsPMF w) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    : (∑ i, w i * √(a i)) ≤ √(∑ i, w i * a i) := by
  let m := ∑ i, w i * √(a i)
  let s := ∑ i, w i * a i
  have hs : 0 ≤ s := sum_nonneg fun i _ => mul_nonneg (hw.nonneg i) (ha i)
  have h (i : ι) : w i * (2 * m * √(a i) - m ^ 2) ≤ w i * a i := by
    apply mul_le_mul_of_nonneg_left _ (hw.nonneg i)
    linarith only [sq_nonneg (√(a i) - m), sq_sqrt (ha i)]
  have ht : m ^ 2 ≤ s := by
    have he := sum_le_sum (s := univ) fun i _ => h i
    simp only [mul_sub, mul_left_comm (w _) (2 * m), sum_sub_distrib, ← mul_sum,
      ← sum_mul, one hw] at he
    change 2 * m * m - 1 * m ^ 2 ≤ s at he
    linarith
  change m ≤ √s
  nlinarith only [sq_sqrt hs, sqrt_nonneg s, ht]

lemma hsq_sum (hw : IsPMF w) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : ℝ} (hb : 0 ≤ b) :
    ∑ i, w i * hsq (a i) b =
      (∑ i, w i * a i) + b - 2 * √b * (∑ i, w i * √(a i)) := by
  have he (i : ι) : w i * hsq (a i) b =
      w i * a i + w i * b - 2 * √b * (w i * √(a i)) := by
    unfold hsq
    linear_combination w i * sq_sqrt (ha i) + w i * sq_sqrt hb
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, one hw, one_mul]

lemma hsq_mean (hw : IsPMF w) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b : ℝ} (hb : 0 ≤ b) :
    hsq (∑ i, w i * a i) b ≤ ∑ i, w i * hsq (a i) b := by
  have hs : 0 ≤ ∑ i, w i * a i := sum_nonneg fun i _ => mul_nonneg (hw.nonneg i) (ha i)
  rw [hsq_sum hw ha hb]
  unfold hsq
  linarith only [sq_sqrt hs, sq_sqrt hb, mul_le_mul_of_nonneg_left (sqrt_mean hw ha) (sqrt_nonneg b)]

lemma hsq_center (hw : IsPMF w) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b : ℝ} (hb : 0 ≤ b) :
    ∑ i, w i * hsq (a i) (∑ j, w j * a j) ≤ 2 * ∑ i, w i * hsq (a i) b := by
  have hs : 0 ≤ ∑ i, w i * a i := sum_nonneg fun i _ => mul_nonneg (hw.nonneg i) (ha i)
  have hm : 0 ≤ ∑ i, w i * √(a i) :=
    sum_nonneg fun i _ => mul_nonneg (hw.nonneg i) (sqrt_nonneg _)
  rw [hsq_sum hw ha hs, hsq_sum hw ha hb]
  linarith only [sq_sqrt hb, sq_nonneg (√b - ∑ i, w i * √(a i)),
    mul_le_mul_of_nonneg_right (sqrt_mean hw ha) hm]

end Convexity

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p q r : Words n α → ℝ}
variable {u : Fin n → α → ℝ}

lemma marginal_mixture (V : NLatent p) (i : Fin n) (b : α) :
    ∑ v, V.prior v * marg (V.comp v) i b = marg p i b := by
  simp only [marg, push, mul_sum]
  rw [sum_comm]
  simp_rw [V.mixture]

lemma drift_mean (V : NLatent p) (hu : ∀ i, IsPMF (u i)) :
    drift p u ≤ ∑ v, V.prior v * drift (V.comp v) u := by
  unfold drift hell
  simp only [mul_sum]
  rw [sum_comm (f := fun (v : V.ι) (i : Fin n) =>
    ∑ x, V.prior v * hsq (marg (V.comp v) i x) (u i x))]
  apply sum_le_sum
  intro i _
  rw [sum_comm (f := fun v x => V.prior v * hsq (marg (V.comp v) i x) (u i x))]
  apply sum_le_sum
  intro b _
  rw [← marginal_mixture V i b]
  exact hsq_mean V.prior_isPMF (fun v => (marg_pmf (V.comp_isPMF v) i).nonneg b)
    ((hu i).nonneg b)

lemma mean_level (V : NLatent p) (hu : ∀ i, IsPMF (u i)) :
    ∑ v, V.prior v * level (V.comp v) p ≤ 4 * ∑ v, V.prior v * drift (V.comp v) u := by
  have rearrange (f : Fin n → α → ℝ) :
      ∑ v, V.prior v * drift (V.comp v) f =
        ∑ i, ∑ x, ∑ v, V.prior v * hsq (marg (V.comp v) i x) (f i x) := by
    simp only [drift, hell, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hl (q : Words n α → ℝ) : level q p = 2 * drift q (marg p) := by
    rw [level, drift, mul_sum]
  simp only [hl, mul_left_comm (V.prior _) (2:ℝ), ← mul_sum, rearrange]
  have h (i : Fin n) (x : α) : ∑ v, V.prior v * hsq (marg (V.comp v) i x) (marg p i x) ≤
      2 * ∑ v, V.prior v * hsq (marg (V.comp v) i x) (u i x) := by
    rw [← marginal_mixture V i x]
    exact hsq_center V.prior_isPMF (fun v => (marg_pmf (V.comp_isPMF v) i).nonneg x)
      ((hu i).nonneg x)
  have he := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun x _ => h i x
  simp only [← mul_sum] at he
  linarith only [he]

lemma exists_reference (V : NLatent p) :
    ∃ u : Fin n → α → ℝ, (∀ i, IsPMF (u i)) ∧ hell p (tensor u) ≤ budget V := by
  obtain ⟨i, hi, h⟩ := exists_le_mean V.prior_isPMF
    (fun v => divg (V.comp v) p + total (V.comp v))
  refine ⟨marg (V.comp i), marg_pmf (V.comp_isPMF i), ?_⟩
  exact (hell_joint (V.comp_isPMF i) (mixture_pmf V) (prod_pmf (V.comp_isPMF i))
    (mixture_supp V hi) (prod_supp (V.comp_isPMF i))).trans h

def costRow (p q : Words n α → ℝ) := divg q p + total q

def sourceBudget (V : NLatent r) (p : Words n α → ℝ) :=
  ∑ v, V.prior v * costRow p (V.comp v)

lemma mixture_core_mean (V : NLatent p) (S : Finset (Words n α)) (f : Words n α → ℝ) :
    (∑ v, V.prior v * ∑ x ∈ S, V.comp v x * f x) = ∑ x ∈ S, p x * f x := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, V.mixture]

lemma prob_mixture (V : NLatent p) (S : Finset (Words n α)) :
    (∑ v, V.prior v * prob (V.comp v) S) = prob p S := by
  simpa [prob] using mixture_core_mean V S (fun _ => 1)

lemma mean_drift_le (V : NLatent r) (hp : IsPMF p) (hu : ∀ i, IsPMF (u i)) (hs : AbsCont r p)
    (h : ∀ v, V.prior v ≠ 0 → 2 / 3 ≤ prob (V.comp v) (core p (tensor u))) :
    2 / 3 * ∑ v, V.prior v * drift (V.comp v) u ≤
      2 * sourceBudget V p + 9 * hell p (tensor u) + 8 / 5 * prob r (core p (tensor u))ᶜ := by
  have he := mixture_le V (f := fun v => 2 / 3 * drift (V.comp v) u)
    (g := fun v => 2 * costRow p (V.comp v) + 9 * hell p (tensor u) +
      8 / 5 * prob (V.comp v) (core p (tensor u))ᶜ)
    (fun v hv => drift_bound hp hu (V.comp_isPMF v) (supp (mixture_supp V hv) hs) (h v hv))
  simp only [mul_add, mul_left_comm (V.prior _) (2 / 3 : ℝ), mul_left_comm (V.prior _) (2 : ℝ),
    mul_left_comm (V.prior _) (8 / 5 : ℝ), sum_add_distrib, ← mul_sum, ← sum_mul,
    one V.prior_isPMF, one_mul, prob_mixture] at he
  exact he

end
end Solution.Rounding
