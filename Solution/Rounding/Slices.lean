import Solution.Rounding.Condition

/-!
# Normalized fibers of a finite random variable
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

variable {Ω : Type} [Fintype Ω] {p q r : Ω → ℝ}
variable [DecidableEq Ω] {β γ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]

def slice (p : Ω → ℝ) (g : Ω → β) (b : β) := given p (univ.filter fun x => g x = b)

lemma slice_pmf (hp : IsPMF p) (g : Ω → β) (b : β) : IsPMF (slice p g b) :=
  given_pmf hp _

lemma slice_mul (hp : IsPMF p) (g : Ω → β) (b : β) (x : Ω) :
    push g p b * slice p g b x = if g x = b then p x else 0 := by
  simpa [push, slice, prob] using given_mul hp (univ.filter fun x => g x = b) x

lemma slice_pos (hp : IsPMF p) (g : Ω → β) {x : Ω} (hx : p x ≠ 0) :
    push g p (g x) ≠ 0 ∧ slice p g (g x) x ≠ 0 := by
  have he := slice_mul hp g (g x) x
  rw [if_pos rfl] at he
  exact mul_ne_zero_iff.mp (he.trans_ne hx)

lemma slice_support (hp : IsPMF p) {g : Ω → β} {b : β} (hb : push g p b ≠ 0)
    {x : Ω} (hx : slice p g b x ≠ 0) : g x = b ∧ p x ≠ 0 := by
  have h := mul_ne_zero hb hx
  rw [slice_mul hp] at h
  split at h
  · exact ⟨by assumption, h⟩
  · contradiction

lemma sum_slices (hp : IsPMF p) (g : Ω → β) (f : β → Ω → ℝ) :
    (∑ b, push g p b * ∑ x, slice p g b x * f b x) = ∑ x, p x * f (g x) x := by
  simp only [mul_sum, ← mul_assoc, slice_mul hp g, ite_mul, zero_mul]
  rw [sum_comm]
  simp

lemma conditional (hp : IsPMF p) (g : Ω → β) (f : Ω → γ) :
    condH f g p = ∑ b, push g p b * Hvar f (slice p g b) := by
  rw [condH, Hvar_pair_eq_sum_fibers hp f g, add_sub_cancel_left]
  apply sum_congr rfl
  intro b _
  have he : (fun x => if g x = b then p x else 0) =
      (fun x => push g p b * slice p g b x) := funext fun x => (slice_mul hp g b x).symm
  rw [he, push_smul, H_smul (isFinMeas_push (slice_pmf hp g b).nonneg)
    ((isPMF_push (f := g) hp).nonneg b)]
  rfl

lemma slice_recode {g : Ω → β} {f : Ω → γ} (x : Ω)
    (h : ∀ y, g y = g x ↔ f y = f x) :
    push g p (g x) = push f p (f x) ∧ slice p g (g x) = slice p f (f x) := by
  have he : (univ.filter fun y => g y = g x) = (univ.filter fun y => f y = f x) := by
    ext y
    simp [h y]
  unfold push slice
  rw [he]
  exact ⟨rfl,rfl⟩

lemma exp_ct (hp : IsPMF p) (f : Ω → β) :
    ∑ x, p x * log (push f p (f x)) = -(log 2) * Hvar f p := by
  rw [← sum_push_mul f p (fun b => log (push f p b)), Hvar, neg_mul,
    entropy_log (isPMF_push hp), neg_neg]

lemma H_identity (hp : IsPMF p) : Hvar (fun x => x) p = H p :=
  H_push_equiv (Equiv.refl Ω) p hp

lemma H_injective (hp : IsPMF p) {f : Ω → β} (hf : Function.Injective f) :
    Hvar f p = H p := by
  haveI : Nonempty Ω := by
    obtain ⟨x, _⟩ : ∃ x, p x ≠ 0 := by
      by_contra! h
      have := one hp
      simp [h] at this
    exact ⟨x⟩
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  exact (Hvar_eq_of_leftInverse hp id f g hg).trans (H_identity hp)

end
end Solution.Rounding
