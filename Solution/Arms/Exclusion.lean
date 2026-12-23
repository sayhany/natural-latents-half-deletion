import Solution.Arms.Discount
import Solution.Products

/-!
# Total correlation of a law missing the origin

Use the discounted product of its marginals, restricted to the
nonzero words, as the comparison measure in the log-sum inequality.
The factor v is the probability of the current codeword. Its negative
logarithm will be paid from the entropy of the code.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

variable {n : ℕ} {p : Cube n → ℝ}

def loadBits (x : Cube n) := ∑ i, if x i = 0 then (0:ℝ) else 1

def hits (p : Cube n → ℝ) := ∑ x, p x * loadBits x

def restricted (p : Cube n → ℝ) (x : Cube n) :=
  if x = 0 then 0 else Rounding.prodLaw p x * exp (-tariff * loadBits x)

lemma hit_sum (p : Cube n → ℝ) : hits p = ∑ i, marg p i 1 := by
  unfold hits loadBits
  rw [Rounding.marginal_sum p (fun _ v => if v = 0 then 0 else 1)]
  simp [Fin.sum_univ_two,marg,Rounding.marg]

lemma restricted_mass (hp : IsPMF p) (S : Finset (Fin n))
    (hz : ∀ i ∉ S, marg p i 1 = 0) :
    mass (restricted p) = (∏ i ∈ S, (1-marg p i 1/8)) - ∏ i ∈ S, (1-marg p i 1) := by
  let f (_i : Fin n) (v : Bit) := -tariff * (if v = 0 then 0 else 1)
  have h₀ (i) : marg p i 0 = 1 - marg p i 1 :=
    eq_sub_of_add_eq (bit_mass (Rounding.marg_pmf hp i))
  have h₁ (i) : (∑ v, marg p i v * exp (f i v)) = 1-marg p i 1/8 := by
    simp [f,Fin.sum_univ_two,h₀,tariff,exp_log (by norm_num : (0:ℝ) < 7/8)]
    ring
  have he (x : Cube n) : restricted p x =
      Rounding.tensor (marg p) x * exp (∑ i, f i (x i)) - if x = 0 then Rounding.tensor (marg p) 0 else 0 := by
    by_cases h : x = 0
    · simp [h,restricted,f]
    simp only [restricted,if_neg h,sub_zero,f,loadBits,mul_sum]
    rfl
  rw [mass,sum_congr rfl (fun x _ => he x),sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _),
    Rounding.marginal_prod (marg p) f]
  simp only [h₁,Rounding.tensor,Pi.zero_apply,h₀]
  congr 1
  · exact (prod_subset (subset_univ S) fun i _ hi => by rw [hz i hi]; norm_num).symm
  exact (prod_subset (subset_univ S) fun i _ hi => by rw [hz i hi]; norm_num).symm

lemma without_zero (hp : IsPMF p) (hzero : p 0 = 0) :
    0 < mass (restricted p) ∧
      -log (mass (restricted p)) ≤ log 2 * tc p + tariff * hits p := by
  have hq : IsFinMeas (restricted p) := by
    intro x
    unfold restricted
    split
    · exact le_rfl
    exact mul_nonneg ((Rounding.prod_pmf hp).nonneg x) (exp_pos _).le
  have hs : AbsCont p (restricted p) := by
    intro x hx
    unfold restricted at hx
    split at hx
    · rwa [show x = 0 by assumption]
    exact Rounding.prod_supp hp x ((mul_eq_zero.mp hx).resolve_right (exp_pos _).ne')
  have hm : 0 < mass (restricted p) := by
    by_contra! h
    have h₀ : ∑ x, p x = 0 := by
      apply sum_eq_zero
      intro x hx
      exact hs x (le_antisymm ((single_le_sum (fun j _ => hq j) hx).trans h) (hq x))
    linarith only [h₀,mass_one hp]
  refine ⟨hm,?_⟩
  have h (x) : -(p x * (log (p x) - log (Rounding.prodLaw p x))) -
      tariff * (p x * loadBits x) ≤
      (mass (restricted p))⁻¹ * restricted p x - p x + p x * log (mass (restricted p)) := by
    have he := Rounding.weighted_sub (hp.nonneg x) (hq x) (hs x) (inv_pos.mpr hm)
    rw [log_inv] at he
    by_cases hx : p x = 0
    · simp only [hx] at he ⊢
      linarith only [he]
    have hy : x ≠ 0 := by rintro rfl; contradiction
    have ht : Rounding.prodLaw p x ≠ 0 := mt (Rounding.prod_supp hp x) hx
    rw [show log (restricted p x) = log (Rounding.prodLaw p x) + -tariff*loadBits x by
      rw [restricted,if_neg hy,log_mul ht (exp_pos _).ne',log_exp]] at he
    linarith only [he]
  have hi := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_sub_distrib,sum_neg_distrib,← mul_sum,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,← sum_mul,mass_one hp,show (∑ i, restricted p i) = mass (restricted p) from rfl,
    inv_mul_cancel₀ hm.ne'] at hi
  change -Rounding.total p - tariff*hits p ≤ _ at hi
  rw [Rounding.total_entropy hp] at hi
  unfold tc
  change -(log 2 * ((∑ i, H (marg p i)) - H p)) - _ ≤ _ at hi
  linarith only [hi]

lemma nonzero_charge (hp : IsPMF p) (hzero : p 0 = 0) (S : Finset (Fin n))
    (hz : ∀ i ∉ S, marg p i 1 = 0) {v w : ℝ} (hv : 0 < v) (ht : v ≤ 1)
    (hc : ∀ i ∈ S, v*marg p i 1 ≤ w) (hw : w < 1) :
    toll - S.card*loss w ≤ log 2 * tc p - log v + tariff * hits p := by
  have h := without_zero hp hzero
  have hu (i) : marg p i 1 ≤ 1 := by
    have h' : IsPMF (marg p i) := Rounding.marg_pmf hp i
    linarith only [bit_mass h',h'.nonneg 0]
  have hd := discount_price S (fun i => marg p i 1)
    (fun i => (Rounding.marg_pmf hp i).nonneg _) hu hv ht hc hw h.1 (restricted_mass hp S hz)
  linarith only [hd,h.2]

end
end Solution.Arms
