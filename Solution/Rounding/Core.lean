import Solution.Rounding.Tail

/-!
# A common region dominated by a product

Fix a reference product R close in Hellinger distance to the mixture p.
Conditioning a component on the region p ≤ 4R gives a law of controlled
divergence both to R and to the product of the component marginals.
Projection then controls the sum of marginal Hellinger distances.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

variable {Ω : Type} [Fintype Ω] {p q r : Ω → ℝ}
variable [DecidableEq Ω]

def core (p r : Ω → ℝ) := univ.filter fun x => p x ≤ 4 * r x

lemma core_small (hp : IsPMF p) (hr : IsPMF r) : prob p (core p r)ᶜ ≤ 4 * hell p r := by
  have hs : ∑ x ∈ (core p r)ᶜ, hsq (p x) (r x) ≤ hell p r :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun x hx => mass_of_high (hp.nonneg x) (hr.nonneg x) ?_
  simp only [core, mem_compl, mem_filter, mem_univ, true_and, not_le] at hx
  exact hx.le

lemma core_supp (hp : IsPMF p) (hq : IsPMF q) (h : AbsCont q p)
    (hc : 0 < prob q (core p r)) : AbsCont (given q (core p r)) r := by
  refine given_supp_on hq hc ?_
  intro x hx hx₀
  apply h
  have ht := (mem_filter.mp hx).2
  linarith only [ht, hx₀, hp.nonneg x]

lemma core_cost (hp : IsPMF p) (hr : IsPMF r) (hq : IsPMF q) (h : AbsCont q p) :
    prob q (core p r) * divg (given q (core p r)) r ≤ 2 * divg q p + 9 * hell p r := by
  apply (given_divg_le hq hr _).trans
  rw [← sum_δ hq hp, hell, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_sum_compl (core p r) (fun x => 2 * δ (q x) (p x) + 9 * hsq (p x) (r x))]
  apply add_le_add
  · exact sum_le_sum fun x hx => δ_transfer (hq.nonneg x) (hp.nonneg x)
      (hr.nonneg x) (h x) (mem_filter.mp hx).2
  apply sum_le_sum
  intro x hx
  simp only [core, mem_compl, mem_filter, mem_univ, true_and, not_le] at hx
  linarith only [hx, mass_of_high (hp.nonneg x) (hr.nonneg x) hx.le,
    δ_nonneg (hq.nonneg x) (hp.nonneg x) (h x), hr.nonneg x]

lemma prob_ratio {K : ℝ} (h : ∀ x, q x ≤ K * p x) (S : Finset Ω) :
    prob q S ≤ K * prob p S := by
  rw [prob, prob, mul_sum]
  exact sum_le_sum fun x _ => h x

section Marginals

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p q r : Words n α → ℝ}
variable {u : Fin n → α → ℝ}

def drift (p : Words n α → ℝ) (u : Fin n → α → ℝ) :=
  ∑ i, hell (marg p i) (u i)

lemma drift_nn (p : Words n α → ℝ) (u : Fin n → α → ℝ) : 0 ≤ drift p u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma level_tri (p q : Words n α → ℝ) (u : Fin n → α → ℝ) :
    level q p ≤ 4 * (drift q u + drift p u) := by
  unfold level drift
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  rw [hell_symm (marg p i) (u i)]
  linarith only [hell_tri (marg q i) (u i) (marg p i)]

lemma joint_drift (hq : IsPMF q) (hu : ∀ i, IsPMF (u i)) (hr : IsPMF r)
    (h : AbsCont r (prodLaw q)) (h' : AbsCont r (tensor u)) :
    drift q u ≤ divg r (prodLaw q) + divg r (tensor u) := by
  rw [prodLaw, projection hr h, projection hr h']
  have he := sum_le_sum (s := univ) fun i _ =>
    hell_joint (marg_pmf hr i) (marg_pmf hq i) (hu i) (marg_supp hr h i) (marg_supp hr h' i)
  rw [sum_add_distrib] at he
  unfold drift
  linarith only [he, total_nonneg hr]

lemma drift_bound (hp : IsPMF p) (hu : ∀ i, IsPMF (u i)) (hq : IsPMF q) (h : AbsCont q p)
    (hc : 2 / 3 ≤ prob q (core p (tensor u))) :
    2 / 3 * drift q u ≤ 2 * (divg q p + total q) + 9 * hell p (tensor u) +
      8 / 5 * prob q (core p (tensor u))ᶜ := by
  let C := core p (tensor u)
  have h₀ : 0 < prob q C := by unfold C; linarith
  have hd := joint_drift hq hu (given_pmf hq C) (supp (given_supp q C) (prod_supp hq))
    (core_supp hp hq h h₀)
  have he := given_cost hq (prod_pmf hq) (prod_supp hq) C
  have hi := mul_le_mul_of_nonneg_left hd h₀.le
  change _ ≤ 8 / 5 * (total q + prob q Cᶜ) at he
  unfold C at *
  linarith only [he, hi, core_cost hp (tensor_pmf hu) hq h, total_nonneg hq,
    mul_le_mul_of_nonneg_right hc (drift_nn q u)]

end Marginals

end
end Solution.Rounding
