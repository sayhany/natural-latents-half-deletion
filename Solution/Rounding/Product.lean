import Solution.Rounding.Divergence

/-!
# Total correlation as divergence to the closest product

We use both the projection identity for each law and the mixture identity
that compares marginal divergences to total correlation of a mixture.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

abbrev Words (n : ℕ) (α : Type) := Fin n → α

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p q r : Words n α → ℝ}

def tensor (u : Fin n → α → ℝ) (x : Words n α) := ∏ i, u i (x i)

def marg (p : Words n α → ℝ) (i : Fin n) := push (coordinateView i) p

def prodLaw (p : Words n α → ℝ) := tensor (marg p)

def total (p : Words n α → ℝ) := divg p (prodLaw p)

lemma tensor_pmf {u : Fin n → α → ℝ} (hu : ∀ i, IsPMF (u i)) : IsPMF (tensor u) := by
  refine ⟨fun x => prod_nonneg fun i _ => (hu i).nonneg _, ?_⟩
  unfold mass tensor
  rw [← Fintype.prod_sum u]
  simp [fun i => one (hu i)]

lemma marg_pmf (hp : IsPMF p) (i : Fin n) : IsPMF (marg p i) :=
  isPMF_push hp

lemma prod_pmf (hp : IsPMF p) : IsPMF (prodLaw p) := tensor_pmf (marg_pmf hp)

lemma marg_le {K : ℝ} (h : ∀ x, p x ≤ K * q x) (i : Fin n) (v : α) :
    marg p i v ≤ K * marg q i v := by
  unfold marg push
  rw [mul_sum]
  exact sum_le_sum fun _ _ => h _

lemma le_marg (hp : IsPMF p) (x : Words n α) (i : Fin n) : p x ≤ marg p i (x i) :=
  single_le_sum (fun y _ => hp.nonneg y) (mem_filter.mpr ⟨mem_univ x, rfl⟩)

lemma prod_supp (hp : IsPMF p) : AbsCont p (prodLaw p) := by
  intro x hx
  by_contra h
  have hpos := lt_of_le_of_ne (hp.nonneg x) (Ne.symm h)
  exact (prod_pos (s := univ) (fun i _ => hpos.trans_le (le_marg hp x i))).ne' hx

lemma total_nonneg (hp : IsPMF p) : 0 ≤ total p :=
  divg_nonneg hp (prod_pmf hp) (prod_supp hp)

lemma marginal_sum (p : Words n α → ℝ) (f : Fin n → α → ℝ) :
    (∑ x, p x * ∑ i, f i (x i)) = ∑ i, ∑ v, marg p i v * f i v := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (sum_push_mul (coordinateView i) p (f i)).symm

lemma marginal_prod (u : Fin n → α → ℝ) (f : Fin n → α → ℝ) :
    (∑ x, tensor u x * exp (∑ i, f i (x i))) = ∏ i, ∑ v, u i v * exp (f i v) := by
  simp only [tensor, Real.exp_sum, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i v => u i v * exp (f i v))).symm

lemma log_tensor {u : Fin n → α → ℝ} (h : AbsCont p (tensor u)) :
    (∑ x, p x * log (tensor u x)) = ∑ i, ∑ v, marg p i v * log (u i v) := by
  rw [← marginal_sum p (fun i v => log (u i v))]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : p x = 0
  · simp [hx]
  have hn : ∀ i ∈ (univ : Finset (Fin n)), u i (x i) ≠ 0 :=
    fun _ hi hi₀ => hx (h x (prod_eq_zero hi hi₀))
  rw [tensor, Real.log_prod hn]

lemma total_entropy (hp : IsPMF p) :
    total p = log 2 * ((∑ i, H (marg p i)) - H p) := by
  rw [total, prodLaw, divg_entropy hp, log_tensor (prod_supp hp), mul_sub, mul_sum]
  simp_rw [fun i => entropy_log (marg_pmf hp i), sum_neg_distrib]
  ring

lemma projection (hp : IsPMF p) {u : Fin n → α → ℝ} (h : AbsCont p (tensor u)) :
    divg p (tensor u) = total p + ∑ i, divg (marg p i) (u i) := by
  rw [divg_entropy hp, log_tensor h, total_entropy hp]
  simp only [fun i => divg_entropy (q := u i) (marg_pmf hp i), sum_sub_distrib, ← mul_sum]
  ring

lemma marg_supp (hp : IsPMF p) {u : Fin n → α → ℝ} (h : AbsCont p (tensor u)) (i : Fin n) :
    AbsCont (marg p i) (u i) := by
  intro v hv
  unfold marg push
  apply sum_eq_zero
  intro x hx
  have he : x i = v := (mem_filter.mp hx).2
  exact h x (prod_eq_zero (mem_univ i) (he.symm ▸ hv : u i (x i) = 0))

lemma total_le (hp : IsPMF p) {u : Fin n → α → ℝ} (hu : ∀ i, IsPMF (u i))
    (h : AbsCont p (tensor u)) : total p ≤ divg p (tensor u) := by
  rw [projection hp h]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
    divg_nonneg (marg_pmf hp i) (hu i) (marg_supp hp h i))

lemma hell_projection (hp : IsPMF p) {u : Fin n → α → ℝ} (hu : ∀ i, IsPMF (u i))
    (h : AbsCont p (tensor u)) : ∑ i, hell (marg p i) (u i) ≤ divg p (tensor u) := by
  rw [projection hp h]
  exact le_add_of_nonneg_of_le (total_nonneg hp) (sum_le_sum fun i _ =>
    hell_le (marg_pmf hp i) (hu i) (marg_supp hp h i))

def budget (V : NLatent p) := ∑ v, V.prior v * (divg (V.comp v) p + total (V.comp v))

lemma budget_nonneg (V : NLatent p) : 0 ≤ budget V := by
  have h := mixture_le V (f := fun _ => 0)
    (g := fun v => divg (V.comp v) p + total (V.comp v))
    (fun v hv => add_nonneg
      (divg_nonneg (V.comp_isPMF v) (mixture_pmf V) (mixture_supp V hv))
      (total_nonneg (V.comp_isPMF v)))
  simpa [budget] using h

lemma mixture_projection (V : NLatent p) :
    (∑ v, V.prior v * (total (V.comp v) +
      ∑ i, divg (marg (V.comp v) i) (marg p i))) =
    (∑ v, V.prior v * divg (V.comp v) p) + total p := by
  rw [total, ← mixture_divg]
  apply sum_congr rfl
  intro v _
  by_cases hv : V.prior v = 0
  · simp [hv]
  rw [prodLaw, projection (V.comp_isPMF v) (supp (mixture_supp V hv) (prod_supp (mixture_pmf V)))]

end
end Solution.Rounding
