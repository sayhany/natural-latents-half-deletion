import Solution.Spectrum.Partition

/-!
# Entropy-penalized rounding with coefficients 4.6 and 6.6

Averaging over the shared race on the reserved region gives the two
prices in the power comparison. No residual additive term remains.
-/

namespace Solution.Spectrum
open stoch_to_det Finset Real Rounding
noncomputable section

open Coupling (draw draw_pmf joint_draw)

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p : Words n α → ℝ} (V : NLatent p)
variable (O : Offer (amplitude V)) {g : Words n α → Words n α}
  {r : (Words n α → V.ι) → ℝ}

lemma average_outside (hr : IsPMF r) (he : ∀ x, push (fun f => f x) r = draw V x)
    (x : Words n α) :
    (∑ f, r f * outside V O f x) = log (p x) - 2 * log (1 - O.t) - prediction V x := by
  have h := sum_push_mul (fun f : Words n α → V.ι => f x) r (fun j => log (model V j x))
  rw [he] at h
  simp only [outside,mul_sub,sum_sub_distrib,← sum_mul,one hr,one_mul,prediction,h]

lemma average_cost (hr : IsPMF r) (he : ∀ x, push (fun f => f x) r = draw V x)
    (hh : 2 * log 2 * prob p O.Cᶜ * (∑ f, r f * Hvar f (given p O.Cᶜ)) ≤
        ∑ x ∈ O.Cᶜ, p x * (4 * info V x + 2 * log 2)) :
    ∑ f, r f * sampleCost V O f ≤ 4.6 * budget V + 2 * ∑ x, p x * info V x := by
  have ht : (∑ f, r f * ∑ x ∈ O.Cᶜ, p x * outside V O f x) =
      ∑ x ∈ O.Cᶜ, p x * (log (p x) - 2 * log (1 - O.t) - prediction V x) := by
    simp only [mul_sum,mul_left_comm (r _) (p _)]
    rw [sum_comm]
    simp only [← mul_sum,average_outside V O hr he]
  apply le_trans _ (pricing V O)
  simp only [sampleCost,mul_add,sum_add_distrib,← sum_mul,one hr,one_mul,ht,
    mul_left_comm (r _) (2*log 2 * prob p O.Cᶜ),← mul_sum (a := 2*log 2 * prob p O.Cᶜ),
    tailCost]
  simp only [mul_add,sum_add_distrib,← sum_mul] at hh
  linarith only [hh]

variable [Inhabited α]

theorem rounding (hg : Optimal p g) :
    regret p (profile p g) ≤ 4.6 * budget V + 2 * ∑ x, p x * info V x := by
  obtain ⟨O⟩ : Nonempty (Offer (amplitude V)) := offer V.prior_isPMF (unit_root V) rfl
  obtain ⟨r,hr,he,hh⟩ := maps V O.Cᶜ
  apply le_trans _ (average_cost V O hr he hh)
  conv_lhs => rw [← one_mul (regret _ _),← one hr,sum_mul]
  apply sum_le_sum
  intro f _
  by_cases hf : r f = 0
  · simp [hf]
  apply mul_le_mul_of_nonneg_left _ (hr.nonneg f)
  apply partition V O f hg
  intro x _
  rw [← he]
  exact (Coupling.push_pos hr (fun k => k x) hf).ne'

theorem six_six (hg : Optimal p g) : regret p (profile p g) ≤ 6.6 * budget V := by
  linarith only [rounding V hg,info_le V]

end
end Solution.Spectrum
