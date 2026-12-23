import Solution.Rounding.Layers
import Solution.Rounding.BoundTrim

/-!
# Regret of the optimal partition

A fractional switch suffices on the retained entries. For the remaining
entries we apply the layer estimate component by component. The result
has no dependence on the alphabet, dimension, or latent cardinality.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p q r : Words n α → ℝ}
variable {g : Words n α → Words n α}

lemma comparison_loss (hp : IsPMF p) (hq : IsPMF q) (h : AbsCont q p)
    {t : ℝ} (ht : 0 < t) (E : Finset (Words n α)) :
    ∑ x ∈ E, q x * (log (p x) - log (prodLaw q x)) ≤
      total q + t + prob q E * (-log t) := by
  have he (x : Words n α) :
      q x * (log (p x) - log (prodLaw q x)) ≤
        δ (q x) (prodLaw q x) + t * p x + q x * (-log t) := by
    unfold δ
    linarith only [weighted_sub (hq.nonneg x) (hp.nonneg x) (h x) ht,
      (prod_pmf hq).nonneg x]
  have hd : ∑ x ∈ E, δ (q x) (prodLaw q x) ≤ total q := by
    rw [total, ← sum_δ hq (prod_pmf hq)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun x _ _ =>
      δ_nonneg (hq.nonneg x) ((prod_pmf hq).nonneg x) (prod_supp hq x))
  apply (sum_le_sum (s := E) fun x _ => he x).trans
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  exact add_le_add_left (add_le_add hd (mul_le_of_le_one_right ht.le (prob_le hp E))) _

variable [Inhabited α]

lemma row_regret (hp : IsPMF p) (hg : Optimal p g) (hq : IsPMF q) (h : AbsCont q p)
    {t : ℝ} (ht : 0 < t) (E : Finset (Words n α)) :
    ∑ x ∈ E, q x * (log (p x) - profile p g x) ≤
      (3 * (-log t)) * prob q E + 4 * costRow p q + 7 * t := by
  have hh := add_le_add (comparison_loss hp hq h ht E) (layers hp hg hq h ht E)
  rw [← sum_add_distrib] at hh
  simp only [← mul_add, sub_add_sub_cancel] at hh
  unfold costRow
  linarith only [hh, total_nonneg hq]

lemma bad_regret (V : NLatent p) (hg : Optimal p g) {t : ℝ} (ht : 0 < t)
    (G : V.ι → Finset (Words n α)) :
    ∑ v, V.prior v * (∑ x ∈ (G v)ᶜ, V.comp v x * (log (p x) - profile p g x)) ≤
      (3 * (-log t)) * discarded V G + 4 * budget V + 7 * t := by
  have he := mixture_le V (f := fun v => ∑ x ∈ (G v)ᶜ, V.comp v x * (log (p x) - profile p g x))
    (g := fun v => (3 * (-log t)) * prob (V.comp v) (G v)ᶜ +
      4 * costRow p (V.comp v) + 7 * t) (fun v hv =>
        row_regret (mixture_pmf V) hg (V.comp_isPMF v) (mixture_supp V hv) ht _)
  apply he.trans_eq
  simp only [mul_add (V.prior _) _ (7 * t), mul_add (V.prior _) _ (4 * _),
    mul_left_comm (V.prior _) (3 * (-log t)), mul_left_comm (V.prior _) (4 : ℝ),
    sum_add_distrib, ← mul_sum, ← sum_mul, one V.prior_isPMF, one_mul]
  rfl

lemma global_row (hp : IsPMF p) (hg : Optimal p g) (hq : IsPMF q) (h : AbsCont q p) :
    ∑ x, q x * (log (p x) - profile p g x) ≤ 4 + 3 * costRow p q := by
  have he := variational_log hq hp h (gain p q g 1) 1 (gain_exp hp hg hq)
  simp only [gain_eq hq, log_one, mul_zero, add_zero, ← sum_div, mul_sub, sum_sub_distrib] at he
  simp only [costRow, total, divg, mul_sub, sum_sub_distrib] at *
  have ht := total_nonneg hq
  simp only [total, divg, mul_sub, sum_sub_distrib] at ht
  linarith only [he, ht]

lemma global_regret (V : NLatent p) (hg : Optimal p g) :
    regret p (profile p g) ≤ 4 + 3 * budget V := by
  have he := mixture_le V (f := fun v => ∑ x, V.comp v x * (log (p x) - profile p g x))
    (g := fun v => 4 + 3 * costRow p (V.comp v))
    (fun v hv => global_row (mixture_pmf V) hg (V.comp_isPMF v) (mixture_supp V hv))
  rw [mixture_mean V (fun x => log (p x) - profile p g x)] at he
  simp only [mul_add (V.prior _) _ (3 * _), sum_add_distrib, mul_left_comm (V.prior _) (3 : ℝ),
    ← mul_sum, ← sum_mul, one V.prior_isPMF, one_mul] at he
  exact he

omit [Inhabited α] in
lemma retained_fit (V : NLatent p) {G : V.ι → Finset (Words n α)}
    (hc : 0 < retained V G) :
    ∑ x, kept V G x * (log (p x) - log (prodLaw (trimmed V G) x)) ≤
      retained V G * total (trimmed V G) := by
  have he := mul_le_mul_of_nonneg_left (divg_nonneg (trim_pmf V G hc)
    (mixture_pmf V) (trim_supp V G)) hc.le
  simp only [divg, mul_sum, ← mul_assoc, trim_mul V G hc] at he
  simp only [total, divg, mul_sum, ← mul_assoc, trim_mul V G hc]
  apply le_of_sub_nonneg
  rw [← sum_sub_distrib]
  simpa only [← mul_sub, sub_sub_sub_cancel_right, mul_zero] using he

lemma kept_regret (V : NLatent p) (hg : Optimal p g) {G : V.ι → Finset (Words n α)}
    (hc : 0 < retained V G) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    ∑ x, kept V G x * (log (p x) - profile p g x) ≤
      retained V G * total (trimmed V G) + 4 * t + 2 * (-log t) * discarded V G := by
  have ha : AbsCont (kept V G) (prodLaw (trimmed V G)) := by
    intro x hx
    rw [← trim_mul V G hc x, prod_supp (trim_pmf V G hc) x hx, mul_zero]
  have hh := switch (mixture_pmf V) hg (marg_pmf (trim_pmf V G hc)) (kept_nn V G) ha
    zero_le_one (fun x => by simpa using kept_le V G x) (by linarith : 0 < 1-t) (by linarith)
  rw [kept_total, sub_sub_cancel, show 1 - retained V G = discarded V G by
    linarith [retained_add V G]] at hh
  have he := add_le_add (retained_fit V hc) hh
  rw [← sum_add_distrib] at he
  simp only [prodLaw, ← mul_add, sub_add_sub_cancel] at he
  have hb : toll (1-t) * retained V G ≤ 4 * t :=
    (mul_le_mul_of_nonneg_right (toll_le ht.le ht') hc.le).trans
      (mul_le_of_le_one_right (by positivity) (by linarith [retained_add V G, discarded_nn V G]))
  change _ ≤ retained V G * total (trimmed V G) + (toll (1-t) * retained V G +
    toll t * discarded V G) at he
  rw [show toll t = 2 * (-log t) by unfold toll; ring] at he
  linarith only [he, hb]

omit [Inhabited α] in
lemma split_regret (V : NLatent p) (G : V.ι → Finset (Words n α)) (L : Words n α → ℝ) :
    regret p L = (∑ x, kept V G x * (log (p x) - L x)) +
      ∑ v, V.prior v * (∑ x ∈ (G v)ᶜ, V.comp v x * (log (p x) - L x)) := by
  rw [regret, ← mixture_mean V (fun x => log (p x) - L x),
    kept_mean V G (fun x => log (p x) - L x), ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [← mul_add, sum_add_sum_compl]

lemma small_regret (V : NLatent p) (hg : Optimal p g) {b : ℝ} (hb : 0 < b)
    (hs : budget V ≤ b) (hs' : 384 * b ≤ 1) :
    regret p (profile p g) ≤ 1800 * b := by
  obtain ⟨G, hc, hm, hl, ht⟩ := good_part V hb hs hs'
  have ha := kept_regret V hg (by linarith : 0 < retained V G) hb (by linarith)
  have hd := bad_regret V hg hb G
  rw [split_regret V G]
  linarith only [ha, hd, hb, hl, hs, ht]

/-- Universal rounding bound for a deterministic partition penalized by
its entropy, in natural units. -/
theorem regret_bound (V : NLatent p) (hg : Optimal p g) :
    regret p (profile p g) ≤ 1800 * budget V := by
  have he (b : ℝ) (hb : 0 < b) (hs : budget V ≤ b) :
      regret p (profile p g) ≤ 1800 * b := by
    rcases le_total (384 * b) 1 with h|h
    · linarith only [small_regret V hg hb hs h, hb]
    · linarith only [global_regret V hg, hs, h]
  by_contra! h
  let b := (regret p (profile p g) / 1800 + budget V) / 2
  have hb : 0 < b := by unfold b; linarith [budget_nonneg V]
  have hs : budget V ≤ b := by unfold b; linarith
  have ht := he b hb hs
  unfold b at ht
  linarith only [ht,h]

end
end Solution.Rounding
