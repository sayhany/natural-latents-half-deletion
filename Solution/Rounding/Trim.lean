import Solution.Rounding.Bounded

/-!
# Trimming a joint law

Retain an event depending on both the component and the word, and
renormalize. The budget of the resulting mixture, times the retained
mass, is controlled by the original budget and the deleted mass.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

variable {Ω : Type} [Fintype Ω] {p q r : Ω → ℝ}
variable [DecidableEq Ω]

def kept (V : NLatent p) (G : V.ι → Finset Ω) (x : Ω) :=
  ∑ v, V.prior v * (if x ∈ G v then V.comp v x else 0)

def retained (V : NLatent p) (G : V.ι → Finset Ω) :=
  ∑ v, V.prior v * prob (V.comp v) (G v)

def discarded (V : NLatent p) (G : V.ι → Finset Ω) :=
  ∑ v, V.prior v * prob (V.comp v) (G v)ᶜ

def cutPrior (V : NLatent p) (G : V.ι → Finset Ω) (v : V.ι) :=
  V.prior v * prob (V.comp v) (G v) / retained V G

def trimmed (V : NLatent p) (G : V.ι → Finset Ω) (x : Ω) := kept V G x / retained V G

variable (V : NLatent p) (G : V.ι → Finset Ω)

lemma discarded_nn : 0 ≤ discarded V G :=
  sum_nonneg fun v _ => mul_nonneg (V.prior_isPMF.nonneg v) (prob_nn (V.comp_isPMF v) (G v)ᶜ)

lemma retained_add : retained V G + discarded V G = 1 := by
  rw [retained, discarded, ← sum_add_distrib]
  simp_rw [← mul_add, fun v => prob_add (V.comp_isPMF v) (G v), mul_one]
  exact one V.prior_isPMF

lemma kept_nn (x : Ω) : 0 ≤ kept V G x := by
  refine sum_nonneg fun v _ => mul_nonneg (V.prior_isPMF.nonneg v) ?_
  split
  · exact (V.comp_isPMF v).nonneg x
  · exact le_rfl

lemma kept_le (x : Ω) : kept V G x ≤ p x := by
  rw [← V.mixture]
  apply sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_left _ (V.prior_isPMF.nonneg v)
  split
  · exact le_rfl
  · exact (V.comp_isPMF v).nonneg x

lemma kept_mean (f : Ω → ℝ) :
    (∑ x, kept V G x * f x) = ∑ v, V.prior v * ∑ x ∈ G v, V.comp v x * f x := by
  unfold kept
  simp only [sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ite_mul, zero_mul, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]

lemma kept_total : ∑ x, kept V G x = retained V G := by
  simpa [retained, prob] using kept_mean V G (fun _ => 1)

lemma trim_mul (hc : 0 < retained V G) (x : Ω) :
    retained V G * trimmed V G x = kept V G x := mul_div_cancel₀ _ hc.ne'

lemma trim_supp : AbsCont (trimmed V G) p := by
  intro x hx
  have he := le_antisymm ((kept_le V G x).trans_eq hx) (kept_nn V G x)
  simp [trimmed, he]

lemma cutPrior_pmf (hc : 0 < retained V G) : IsPMF (cutPrior V G) := by
  refine ⟨fun v => div_nonneg (mul_nonneg (V.prior_isPMF.nonneg v)
    (prob_nn (V.comp_isPMF v) _)) hc.le, ?_⟩
  rw [mass]
  unfold cutPrior
  rw [← sum_div]
  exact div_self hc.ne'

def cut (hc : 0 < retained V G) : NLatent (trimmed V G) where
  ι := V.ι
  fin := V.fin
  dec := V.dec
  prior := cutPrior V G
  comp v := given (V.comp v) (G v)
  prior_isPMF := cutPrior_pmf V G hc
  comp_isPMF v := given_pmf (V.comp_isPMF v) _
  mixture x := by
    simp only [cutPrior, div_mul_eq_mul_div, mul_assoc, fun v => given_mul (V.comp_isPMF v),
      ← sum_div]
    rfl

lemma trim_pmf (hc : 0 < retained V G) : IsPMF (trimmed V G) := mixture_pmf (cut V G hc)

lemma scaled_mean (hc : 0 < retained V G) (f : V.ι → ℝ) :
    retained V G * (∑ v, cutPrior V G v * f v) =
      ∑ v, V.prior v * (prob (V.comp v) (G v) * f v) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  rw [← mul_assoc, cutPrior, mul_div_cancel₀ _ hc.ne', mul_assoc]

section Budget

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p q r : Words n α → ℝ}

lemma cut_cost (V : NLatent p) (G : V.ι → Finset (Words n α)) (hc : 0 < retained V G) :
    retained V G * sourceBudget (cut V G hc) p ≤
      8 / 5 * budget V + 16 / 5 * discarded V G := by
  change retained V G * (∑ v, cutPrior V G v * costRow p (given (V.comp v) (G v))) ≤ _
  rw [scaled_mean V G hc]
  have he := mixture_le V
    (f := fun v => prob (V.comp v) (G v) * costRow p (given (V.comp v) (G v)))
    (g := fun v => 8 / 5 * costRow p (V.comp v) + 16 / 5 * prob (V.comp v) (G v)ᶜ)
    (by
      intro v hv
      unfold costRow
      linarith only [given_cost (V.comp_isPMF v) (mixture_pmf V) (mixture_supp V hv) (G v),
        given_product_cost (V.comp_isPMF v) (G v)])
  apply he.trans_eq
  simp only [mul_add, mul_left_comm (V.prior _) (8 / 5 : ℝ), mul_left_comm (V.prior _) (16 / 5 : ℝ),
    sum_add_distrib, ← mul_sum]
  rfl

lemma trim_divg (V : NLatent p) (G : V.ι → Finset (Words n α)) (hc : 0 < retained V G) :
    retained V G * divg (trimmed V G) p ≤ discarded V G := by
  let r := trimmed V G
  let c := retained V G
  have hr : IsPMF r := trim_pmf V G hc
  have he (x : Words n α) : r x * (log (r x) - log (p x)) ≤ r x * (-log c) := by
    by_cases hz : r x = 0
    · simp [hz]
    have hx := (hr.nonneg x).lt_of_ne (Ne.symm hz)
    have h : c * r x ≤ p x := (trim_mul V G hc x).le.trans (kept_le V G x)
    have ht := log_le_log (mul_pos hc hx) h
    rw [log_mul hc.ne' hx.ne'] at ht
    apply mul_le_mul_of_nonneg_left _ hx.le
    unfold c at *
    linarith only [ht]
  have hh := sum_le_sum (s := univ) fun x _ => he x
  rw [← sum_mul, one hr, one_mul] at hh
  apply (mul_le_mul_of_nonneg_left hh hc.le).trans
  have ht := weighted_log hc.le zero_le_one (by norm_num)
  rw [log_one] at ht
  unfold c
  linarith only [retained_add V G, ht]

end Budget

end
end Solution.Rounding
