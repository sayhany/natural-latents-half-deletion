import Solution.Rounding.Slices

/-!
# Optimal deterministic codes with an entropy charge

Each cell is fitted by the product of its marginals. In the log likelihood
we give the cell weight exponent two. This makes the expected regret equal
to conditional total correlation plus the entropy of the code.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p q r : Words n α → ℝ}
variable {β : Type} [Fintype β] [DecidableEq β]

def profile (p : Words n α → ℝ) (g : Words n α → β) (x : Words n α) :=
  2 * log (push g p (g x)) + log (prodLaw (slice p g (g x)) x)

def regret (p : Words n α → ℝ) (L : Words n α → ℝ) :=
  ∑ x, p x * (log (p x) - L x)

def charge (p : Words n α → ℝ) (g : Words n α → β) :=
  2 * Hvar g p + (∑ i, condH (coordinateView i) g p) - H p

lemma profile_pos (hp : IsPMF p) (g : Words n α → β) {x : Words n α} (hx : p x ≠ 0) :
    push g p (g x) ≠ 0 ∧ prodLaw (slice p g (g x)) x ≠ 0 := by
  obtain ⟨hw, hq⟩ := slice_pos hp g hx
  exact ⟨hw, mt (prod_supp (slice_pmf hp g (g x)) x) hq⟩

lemma product_log_mean (hp : IsPMF p) :
    ∑ x, p x * log (prodLaw p x) = -(log 2) * ∑ i, H (marg p i) := by
  have he := total_entropy hp
  rw [total, divg_entropy hp] at he
  linarith only [he]

lemma regret_eq (hp : IsPMF p) (g : Words n α → β) :
    regret p (profile p g) = log 2 * charge p g := by
  have he : (∑ x, p x * log (prodLaw (slice p g (g x)) x)) =
      -(log 2) * ∑ i, condH (coordinateView i) g p := by
    rw [← sum_slices hp g (fun b x => log (prodLaw (slice p g b) x))]
    simp only [fun b => product_log_mean (slice_pmf hp g b), conditional hp g,
      mul_left_comm (push g p _) (-(log 2)), ← mul_sum]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    rfl
  unfold regret profile charge
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_left_comm (p _) (2 : ℝ),
    ← mul_sum]
  linarith only [he, entropy_log hp, exp_ct hp g]

/-- A maximum over finitely many partitions, using one source word as
the representative of each occupied cell. -/
def Optimal (p : Words n α → ℝ) (g : Words n α → Words n α) : Prop :=
  ∀ d : Words n α → Words n α, (∑ x, p x * profile p d x) ≤ ∑ x, p x * profile p g x

theorem optimal_exists (p : Words n α → ℝ) : ∃ g, Optimal p g := by
  haveI : Nonempty (Words n α → Words n α) := ⟨id⟩
  obtain ⟨g, _, h⟩ := exists_max_image univ (fun d : Words n α → Words n α =>
    ∑ x, p x * profile p d x) univ_nonempty
  exact ⟨g, fun d => h d (mem_univ d)⟩

lemma optimal_extend [Inhabited α] {g : Words n α → Words n α} (hg : Optimal p g)
    (d : Words n α → β) : ∑ x, p x * profile p d x ≤ ∑ x, p x * profile p g x := by
  let d' := Function.invFun d ∘ d
  have hd (x : Words n α) : d (d' x) = d x := Function.invFun_eq ⟨x, rfl⟩
  apply le_trans _ (hg d')
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  have h (y : Words n α) : d y = d x ↔ d' y = d' x :=
    ⟨fun he => congrArg (Function.invFun d) he, fun he => (hd y).symm.trans
      ((congrArg d he).trans (hd x))⟩
  obtain ⟨h₁,h₂⟩ := slice_recode (p := p) x h
  rw [profile, profile, h₁, h₂]

lemma product_fit {u : Fin n → α → ℝ} (hp : IsPMF p) (hu : ∀ i, IsPMF (u i))
    (hs : AbsCont p (tensor u)) :
    ∑ x, p x * log (tensor u x) ≤ ∑ x, p x * log (prodLaw p x) := by
  have he := total_le hp hu hs
  rw [total, divg_entropy hp, divg_entropy hp] at he
  linarith only [he]

lemma prototype_fit (hp : IsPMF p) (d : Words n α → β) (u : β → Fin n → α → ℝ)
    (hu : ∀ b i, IsPMF (u b i)) (hs : ∀ x, p x ≠ 0 → tensor (u (d x)) x ≠ 0) :
    ∑ x, p x * log (tensor (u (d x)) x) ≤
      ∑ x, p x * log (prodLaw (slice p d (d x)) x) := by
  rw [← sum_slices hp d (fun b x => log (tensor (u b) x)),
    ← sum_slices hp d (fun b x => log (prodLaw (slice p d b) x))]
  apply sum_le_sum
  intro b _
  by_cases hb : push d p b = 0
  · simp [hb]
  apply mul_le_mul_of_nonneg_left _ ((isPMF_push (f := d) hp).nonneg b)
  apply product_fit (slice_pmf hp d b) (hu b)
  intro x hx
  by_contra ht
  obtain ⟨he, hn⟩ := slice_support hp hb ht
  exact hs x hn (he.symm ▸ hx)

lemma weight_fit (hp : IsPMF p) (d : Words n α → β) {w : β → ℝ} (hw : IsPMF w)
    (hs : ∀ x, p x ≠ 0 → w (d x) ≠ 0) :
    ∑ x, p x * log (w (d x)) ≤ ∑ x, p x * log (push d p (d x)) := by
  have ha : AbsCont (push d p) w := by
    intro b hb
    apply sum_eq_zero
    intro x hx
    have he := (mem_filter.mp hx).2
    by_contra ht
    exact hs x ht (he.symm ▸ hb)
  have ht := divg_nonneg (isPMF_push hp) hw ha
  simp only [divg, mul_sub, sum_sub_distrib] at ht
  rw [← sum_push_mul d p (fun b => log (w b)), ← sum_push_mul d p (fun b => log (push d p b))]
  exact sub_nonneg.mp ht

lemma compare [Inhabited α] (hp : IsPMF p) {g : Words n α → Words n α} (hg : Optimal p g)
    (d : Words n α → β) {w : β → ℝ} (hw : IsPMF w) (u : β → Fin n → α → ℝ)
    (hu : ∀ b i, IsPMF (u b i)) (hw' : ∀ x, p x ≠ 0 → w (d x) ≠ 0)
    (hu' : ∀ x, p x ≠ 0 → tensor (u (d x)) x ≠ 0) :
    ∑ x, p x * (2 * log (w (d x)) + log (tensor (u (d x)) x)) ≤
      ∑ x, p x * profile p g x := by
  apply le_trans _ (optimal_extend hg d)
  simp only [profile, mul_add, sum_add_distrib, mul_left_comm (p _) (2 : ℝ), ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (weight_fit hp d hw hw') zero_le_two)
    (prototype_fit hp d u hu hu')

end
end Solution.Rounding
