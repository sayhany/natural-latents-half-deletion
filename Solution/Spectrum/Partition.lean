import Solution.Spectrum.Prices

/-!
# Comparing against a deterministic partition

Give the common region one codeword. On its complement, use a
function of the word and the product models of the original rows.
The weights of the latter codewords are chosen after fixing the
function and cost its conditional entropy.
-/

namespace Solution.Spectrum
open stoch_to_det Finset Real Rounding
noncomputable section

open Coupling (draw draw_pmf joint_draw)

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p : Words n α → ℝ} (V : NLatent p)
variable (O : Offer (amplitude V)) {g : Words n α → Words n α}
  (f : Words n α → V.ι)

def hybrid (x : Words n α) : Option V.ι :=
  if x ∈ O.C then none else some (f x)

def prototypes : Option V.ι → Fin n → α → ℝ
  | none => fun i a => (O.u i a)^2
  | some j => marg (V.comp j)

def weights := weight (push f (given p O.Cᶜ)) O.t

def fit (x : Words n α) :=
  2 * log (weights V O f (hybrid V O f x)) +
  log (tensor (prototypes V O (hybrid V O f x)) x)

def outside (x : Words n α) :=
  log (p x) - 2 * log (1 - O.t) - log (model V (f x) x)

def sampleCost :=
  (∑ x ∈ O.C, p x * mainCost V O x) + (∑ x ∈ O.Cᶜ, p x * outside V O f x) +
    2 * log 2 * prob p O.Cᶜ * Hvar f (given p O.Cᶜ)

lemma prototypes_pmf (b : Option V.ι) (i : Fin n) : IsPMF (prototypes V O b i) := by
  cases b with
  | some j => exact marg_pmf (V.comp_isPMF j) i
  | none =>
    refine ⟨fun _ => sq_nonneg _,?_⟩
    simpa only [mass,prototypes,dot,pow_two] using (O.unit i).unit

lemma weight_pos {x : Words n α} (hx : p x ≠ 0) (hc : x ∈ O.Cᶜ) :
    push f (given p O.Cᶜ) (f x) ≠ 0 := by
  have hh := given_mul (mixture_pmf V) O.Cᶜ x
  rw [if_pos hc] at hh
  exact (Coupling.push_pos (given_pmf (mixture_pmf V) O.Cᶜ) f
    (mul_ne_zero_iff.mp (hh.trans_ne hx)).2).ne'

lemma fits (hf : ∀ x, p x ≠ 0 → draw V x (f x) ≠ 0) {x : Words n α} (hx : p x ≠ 0) :
    weights V O f (hybrid V O f x) ≠ 0 ∧ tensor (prototypes V O (hybrid V O f x)) x ≠ 0 := by
  by_cases hc : x ∈ O.C
  · obtain ⟨ht,hu⟩ := mul_ne_zero_iff.mp (main_pos V O hx hc).2.ne'
    simp only [hybrid,if_pos hc,weights,weight,prototypes,square_tensor]
    exact ⟨ht,pow_ne_zero _ hu⟩
  have h := mem_compl.mpr hc
  simp only [hybrid,if_neg hc,weights,weight,prototypes]
  exact ⟨mul_ne_zero (tail_pos V O hx h).2.ne' (weight_pos V O f hx h),
    (row_support V hx (hf x hx)).2.2⟩

lemma fit_main {x : Words n α} (hc : x ∈ O.C) :
    p x * (log (p x) - fit V O f x) = p x * mainCost V O x := by
  by_cases hx : p x = 0
  · simp [hx]
  obtain ⟨ht,hu⟩ := mul_ne_zero_iff.mp (main_pos V O hx hc).2.ne'
  simp only [fit,hybrid,if_pos hc,weights,weight,prototypes,square_tensor,
    mainCost,log_mul ht hu,log_pow]
  push_cast
  ring

lemma fit_tail {x : Words n α} (hc : x ∈ O.Cᶜ) :
    p x * (log (p x) - fit V O f x) = p x * outside V O f x -
      2 * (p x * log (push f (given p O.Cᶜ) (f x))) := by
  by_cases hx : p x = 0
  · simp [hx]
  have ht := (tail_pos V O hx hc).2.ne'
  simp only [fit,hybrid,if_neg (mem_compl.mp hc),weights,weight,prototypes,outside,
    log_mul ht (weight_pos V O f hx hc),model,prodLaw]
  ring

lemma fit_cost : regret p (fit V O f) = sampleCost V O f := by
  have hp := mixture_pmf V
  have he := given_mean hp O.Cᶜ (fun x => log (push f (given p O.Cᶜ) (f x)))
  rw [exp_ct (given_pmf hp _) f] at he
  rw [regret,← sum_add_sum_compl O.C,
    sum_congr rfl (fun x hx => fit_main V O f (x := x) hx),
    sum_congr rfl (fun x hx => fit_tail V O f (x := x) hx),sum_sub_distrib,← mul_sum,← he,
    sampleCost]
  ring

variable [Inhabited α]

lemma partition (hg : Optimal p g) (hf : ∀ x, p x ≠ 0 → draw V x (f x) ≠ 0) :
    regret p (profile p g) ≤ sampleCost V O f := by
  have hp := mixture_pmf V
  have hw := weight_pmf (isPMF_push (f := f) (given_pmf hp O.Cᶜ)) O.lo O.hi
  rw [← fit_cost]
  simp only [regret,mul_sub,sum_sub_distrib]
  apply sub_le_sub_left
  exact Rounding.compare hp hg (hybrid V O f) hw _ (prototypes_pmf V O)
    (fun _ hx => (fits V O f hf hx).1) (fun _ hx => (fits V O f hf hx).2)

end
end Solution.Spectrum
