import Solution.Rounding.Average

/-!
# Low-cost mixtures with bounded density ratios

The key is to pay for the large marginal likelihood ratios separately on
the core and its complement. On the core we compare to a single reference
product. The linear term in that comparison can be averaged exactly.
On the complement we use the two exponential tests from the tail estimate.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p q r : Words n α → ℝ}
variable {u : Fin n → α → ℝ}

def correction (p : Words n α → ℝ) (u : Fin n → α → ℝ) (x : Words n α) :=
  ∑ i, (log (u i (x i)) - log (marg p i (x i)))

lemma correction_eq (q p : Words n α → ℝ) (u : Fin n → α → ℝ) :
    margD q p = (∑ i, divg (marg q i) (u i)) + ∑ x, q x * correction p u x := by
  unfold correction margD
  rw [marginal_sum q (fun i v => log (u i v) - log (marg p i v)), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [divg, divg, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by ring

lemma core_spikes (hp : IsPMF p) (hu : ∀ i, IsPMF (u i)) (hq : IsPMF q) (hr : IsPMF r)
    (h : AbsCont q r) (hsr : AbsCont r p) (hc : 0 < prob q (core p (tensor u))) :
    ∑ x ∈ core p (tensor u), q x * multi q r x ≤
      2 * divg q p + 9 * hell p (tensor u) + 1 / 16 * level q r +
        ∑ x ∈ core p (tensor u), q x * correction r u x := by
  let C := core p (tensor u)
  let a := given q C
  have hs := core_supp hp hq (supp h hsr) hc
  have ha := given_pmf hq C
  have he := mul_le_mul_of_nonneg_left (multi_var ha hq hr (supp (given_supp q C) h) h) hc.le
  rw [given_mean hq C, correction_eq _ _ u, mul_add, mul_add, given_mean hq C] at he
  have hd := projection ha hs
  have ht := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (a :=
    ∑ i, divg (marg a i) (u i)) (total_nonneg ha)) hc.le
  rw [← hd] at ht
  have hl := mul_le_mul_of_nonneg_right (prob_le hq C) (level_nn q r)
  unfold a C at *
  linarith only [ht, hl, he, core_cost hp (tensor_pmf hu) hq (supp h hsr)]

lemma correction_bound (hp : IsPMF p) (hu : ∀ i, IsPMF (u i)) (hr : IsPMF r)
    (hsr : AbsCont r p) (hc : 1 / 2 ≤ prob r (core p (tensor u))) :
    ∑ x ∈ core p (tensor u), r x * correction r u x ≤
      6 * (2 * divg r p + 9 * hell p (tensor u) + drift r u) := by
  let C := core p (tensor u)
  let a := given r C
  have h₀ : 0 < prob r C := by unfold C; linarith
  have ha : IsPMF a := given_pmf hr C
  have hs : AbsCont a (tensor u) := core_supp hp hr hsr h₀
  have h₁ : ∑ x, a x * correction r u x ≤ margD a r := by
    rw [correction_eq a r u]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ =>
      divg_nonneg (marg_pmf ha i) (hu i) (marg_supp ha hs i))
  have hc' : 1 / 2 ≤ prob r C := hc
  have hh (x : Words n α) : a x ≤ 4 * r x := by
    have hi : prob r C * a x ≤ r x := given_bound hr C x
    linarith only [hi, mul_le_mul_of_nonneg_right hc' (ha.nonneg x), hr.nonneg x]
  have h₂ : margD a r ≤ 3 / 2 * level a r := by
    have he := sum_le_sum (s := univ) fun i _ =>
      divg_le (marg_pmf ha i) (marg_pmf hr i) (marg_le hh i)
    unfold margD level
    simp only [← mul_sum] at he ⊢
    linarith only [he]
  have h₃ : prob r C * drift a u ≤ 2 * divg r p + 9 * hell p (tensor u) :=
    (mul_le_mul_of_nonneg_left (hell_projection ha hu hs) h₀.le).trans
      (core_cost hp (tensor_pmf hu) hr hsr)
  have he : ∑ x, a x * correction r u x ≤ 6 * (drift a u + drift r u) := by
    linarith only [h₁, h₂, level_tri r a u]
  have hh' := mul_le_mul_of_nonneg_left he h₀.le
  have hd := mul_le_mul_of_nonneg_right (prob_le hr C) (drift_nn r u)
  rw [← given_mean hr _ (correction r u)]
  change prob r C * (∑ x, a x * correction r u x) ≤ _
  linarith only [hh', hd, h₃]

lemma row_bound (hp : IsPMF p) (hu : ∀ i, IsPMF (u i)) (hq : IsPMF q) (hr : IsPMF r)
    (hsr : AbsCont r p) {K : ℝ} (hK : 1 ≤ K) (h : ∀ x, q x ≤ 16 * K ^ 2 * r x)
    (hc : 2 / 3 ≤ prob q (core p (tensor u))) (he : prob q (core p (tensor u))ᶜ * K ≤ 1) :
    total q + margD q r ≤ divg q r + 3 * costRow p q + 53 / 8 * level q r +
      9 * hell p (tensor u) + ∑ x ∈ core p (tensor u), q x * correction r u x := by
  have hh := supp_le hq h
  have ht := tail_estimate hq hr hK h _ he
  have hl := core_spikes hp hu hq hr hh hsr (by linarith)
  have hb := add_le_add hl ht
  rw [sum_add_sum_compl] at hb
  unfold costRow
  linarith only [hb, margD_le hq hr, divg_nonneg hq hp (supp hh hsr)]

lemma mean_row_bound (V : NLatent r) (hp : IsPMF p) (hu : ∀ i, IsPMF (u i)) (hsr : AbsCont r p)
    {K : ℝ} (hK : 1 ≤ K) (h : ∀ v, V.prior v ≠ 0 → ∀ x, V.comp v x ≤ 16 * K ^ 2 * r x)
    (hc : ∀ v, V.prior v ≠ 0 → 2 / 3 ≤ prob (V.comp v) (core p (tensor u)))
    (he : ∀ v, V.prior v ≠ 0 → prob (V.comp v) (core p (tensor u))ᶜ * K ≤ 1) :
    total r ≤ 3 * sourceBudget V p + 53 / 8 * (∑ v, V.prior v * level (V.comp v) r) +
      9 * hell p (tensor u) + ∑ x ∈ core p (tensor u), r x * correction r u x := by
  let C := core p (tensor u)
  have hb := mixture_le V (f := fun v => total (V.comp v) + margD (V.comp v) r)
    (g := fun v => divg (V.comp v) r + 3 * costRow p (V.comp v) + 53 / 8 * level (V.comp v) r +
      9 * hell p (tensor u) + ∑ x ∈ C, V.comp v x * correction r u x)
    (fun v hv => row_bound hp hu (V.comp_isPMF v) (mixture_pmf V)
      hsr hK (h v hv) (hc v hv) (he v hv))
  unfold margD at hb
  rw [mixture_projection] at hb
  simp only [mul_add, sum_add_distrib, mul_left_comm (V.prior _) (3 : ℝ),
    mul_left_comm (V.prior _) (53 / 8 : ℝ), ← mul_sum, ← sum_mul, one V.prior_isPMF,
    one_mul, mixture_core_mean] at hb
  unfold C at hb
  unfold sourceBudget
  linarith only [hb]

/-- Compare a bounded mixture to an external reference law p. The
component cost and the common high-probability region both use p.
This lets us use the original law for a mixture after trimming. -/
theorem bounded_mixture (V : NLatent r) (hp : IsPMF p) (hu : ∀ i, IsPMF (u i)) (hsr : AbsCont r p)
    {K b : ℝ} (hK : 1 ≤ K) (h : ∀ v, V.prior v ≠ 0 → ∀ x, V.comp v x ≤ 16 * K ^ 2 * r x)
    (hc : ∀ v, V.prior v ≠ 0 → 2 / 3 ≤ prob (V.comp v) (core p (tensor u)))
    (he : ∀ v, V.prior v ≠ 0 → prob (V.comp v) (core p (tensor u))ᶜ * K ≤ 1)
    (hb : 0 < b) (hb' : 384 * b ≤ 1) (hh : hell p (tensor u) ≤ b)
    (hs : sourceBudget V p ≤ 81 / 10 * b) (hd : divg r p ≤ 3 * b)
    (hm : prob r (core p (tensor u))ᶜ ≤ 81 / 20 * b) :
    total r ≤ 1700 * b := by
  have ht : 1 / 2 ≤ prob r (core p (tensor u)) := by
    linarith only [hm, hb', prob_add (mixture_pmf V) (core p (tensor u))]
  have hd' : ∑ v, V.prior v * drift (V.comp v) u ≤ 48 * b := by
    linarith only [mean_drift_le V hp hu hsr hc, hs, hh, hm, hb]
  linarith only [mean_row_bound V hp hu hsr hK h hc he, correction_bound hp hu (mixture_pmf V) hsr ht,
    hd', hd, hs, drift_mean V hu, mean_level V hu, hh, hb]

end
end Solution.Rounding
