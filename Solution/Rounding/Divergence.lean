import Solution.Rounding.Scalar
import stoch_to_det.Toolkit

/-!
# Divergence, change of measure, and elementary mixture identities
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

variable {Ω : Type} [Fintype Ω] {p q r : Ω → ℝ}

lemma one (hp : IsPMF p) : ∑ x, p x = 1 := hp.total

lemma supp (h : AbsCont p q) (g : AbsCont q r) : AbsCont p r :=
  fun x t => h x (g x t)

lemma supp_le (hp : IsPMF p) {K : ℝ} (h : ∀ x, p x ≤ K * q x) : AbsCont p q := by
  intro x hx
  exact le_antisymm (by simpa [hx] using h x) (hp.nonneg x)

def divg (p q : Ω → ℝ) := ∑ x, p x * (log (p x) - log (q x))

def hell (p q : Ω → ℝ) := ∑ x, hsq (p x) (q x)

lemma sum_δ (hp : IsPMF p) (hq : IsPMF q) : ∑ x, δ (p x) (q x) = divg p q := by
  simp only [δ, sum_add_distrib, sum_sub_distrib, one hp, one hq, sub_add_cancel, divg]

lemma hell_le (hp : IsPMF p) (hq : IsPMF q) (h : AbsCont p q) :
    hell p q ≤ divg p q := by
  rw [← sum_δ hp hq]
  exact sum_le_sum fun x _ => hsq_le_δ (hp.nonneg x) (hq.nonneg x) (h x)

lemma divg_nonneg (hp : IsPMF p) (hq : IsPMF q) (h : AbsCont p q) :
    0 ≤ divg p q :=
  (sum_nonneg (fun x _ => sq_nonneg _)).trans (hell_le hp hq h)

lemma hell_joint (hp : IsPMF p) (hq : IsPMF q) (hr : IsPMF r)
    (h : AbsCont p q) (h' : AbsCont p r) :
    hell q r ≤ divg p q + divg p r := by
  rw [← sum_δ hp hq, ← sum_δ hp hr, ← sum_add_distrib]
  exact sum_le_sum fun x _ => hsq_joint (hp.nonneg x) (hq.nonneg x) (hr.nonneg x) (h x) (h' x)

lemma hell_tri (p q r : Ω → ℝ) : hell p r ≤ 2 * (hell p q + hell q r) := by
  unfold hell
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun x _ => hsq_tri _ _ _

lemma hell_symm (p q : Ω → ℝ) : hell p q = hell q p :=
  sum_congr rfl fun _ _ => hsq_symm _ _

lemma divg_le (hp : IsPMF p) (hq : IsPMF q) (h : ∀ x, p x ≤ 4 * q x) :
    divg p q ≤ 3 * hell p q := by
  rw [← sum_δ hp hq, hell, mul_sum]
  exact sum_le_sum fun x _ => δ_le_hsq (hp.nonneg x) (hq.nonneg x) (h x)

lemma variational (hp : IsPMF p) (hq : IsPMF q) (h : AbsCont p q) (f : Ω → ℝ) :
    ∑ x, p x * f x ≤ divg p q + ((∑ x, q x * exp (f x)) - 1) := by
  have he := sum_le_sum (s := univ) fun x _ =>
    scalar_var (hp.nonneg x) (hq.nonneg x) (h x) (f x)
  simp only [mul_sub, mul_one, sum_add_distrib, sum_δ hp hq, sum_sub_distrib, one hq] at he
  exact he

lemma variational_log (hp : IsPMF p) (hq : IsPMF q) (h : AbsCont p q)
    (f : Ω → ℝ) (b : ℝ) (hb : ∑ x, q x * exp (f x) ≤ exp b) :
    ∑ x, p x * f x ≤ divg p q + b := by
  have he := variational hp hq h (fun x => f x - b)
  simp only [mul_sub, exp_sub, ← mul_div_assoc, sum_sub_distrib, ← sum_mul,
    one hp, one_mul, ← sum_div] at he
  linarith only [he, (div_le_one (exp_pos b)).mpr hb]

lemma weighted_sub {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0)
    (ht : 0 < t) : a * (log b - log a) ≤ t * b - a - a * log t := by
  by_cases hz : a = 0
  · simp [hz, mul_nonneg ht.le hb]
  have ha' := ha.lt_of_ne (Ne.symm hz)
  have hb' := hb.lt_of_ne (Ne.symm (mt h hz))
  have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos (mul_pos ht hb') ha')) ha
  rw [Real.log_div (mul_pos ht hb').ne' hz, Real.log_mul ht.ne' hb'.ne',
    mul_sub a (_ / _), mul_div_cancel₀ _ hz] at he
  linarith

lemma weighted_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0) :
    a * (log b - log a) ≤ b - a := by
  simpa using weighted_sub ha hb h (show (0 : ℝ) < 1 by norm_num)

lemma entropy_log (hp : IsPMF p) : (log 2) * H p = -(∑ x, p x * log (p x)) := by
  have h : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  simp only [H, hp.total, lg_eq_log_div, one_div, Real.log_inv, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by field_simp

lemma divg_entropy (hp : IsPMF p) :
    divg p q = -(log 2) * H p - ∑ x, p x * log (q x) := by
  rw [neg_mul, entropy_log hp, neg_neg, ← sum_sub_distrib]
  simp only [divg, mul_sub]

section Mixtures

variable [DecidableEq Ω]

lemma mixture_pmf (V : NLatent p) : IsPMF p := by
  rw [← V.push_snd_joint]
  exact isPMF_push V.joint_isPMF

lemma mixture_supp (V : NLatent p) {v : V.ι} (hv : V.prior v ≠ 0) :
    AbsCont (V.comp v) p := by
  intro x hx
  have h : V.prior v * V.comp v x ≤ p x := by
    rw [← V.mixture]
    exact single_le_sum (fun i _ => mul_nonneg (V.prior_isPMF.nonneg i)
      ((V.comp_isPMF i).nonneg x)) (mem_univ v)
  have h₀ := mul_nonneg (V.prior_isPMF.nonneg v) ((V.comp_isPMF v).nonneg x)
  exact (mul_eq_zero.mp (le_antisymm (h.trans_eq hx) h₀)).resolve_left hv

lemma mixture_mean (V : NLatent p) (f : Ω → ℝ) :
    (∑ v, V.prior v * ∑ x, V.comp v x * f x) = ∑ x, p x * f x := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, V.mixture]

lemma mixture_le (V : NLatent p) {f g : V.ι → ℝ}
    (h : ∀ v, V.prior v ≠ 0 → f v ≤ g v) :
    ∑ v, V.prior v * f v ≤ ∑ v, V.prior v * g v := by
  apply sum_le_sum
  intro v _
  by_cases hv : V.prior v = 0
  · simp [hv]
  exact mul_le_mul_of_nonneg_left (h v hv) (V.prior_isPMF.nonneg v)

lemma mixture_divg (V : NLatent p) (r : Ω → ℝ) :
    ∑ v, V.prior v * divg (V.comp v) r =
      (∑ v, V.prior v * divg (V.comp v) p) + divg p r := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← sum_sub_distrib]
  have he (v : V.ι) : V.prior v * divg (V.comp v) r - V.prior v * divg (V.comp v) p =
      V.prior v * ∑ x, V.comp v x * (log (p x) - log (r x)) := by
    rw [← mul_sub, divg, divg, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  exact mixture_mean V _

lemma mixture_entropy (V : NLatent p) :
    (∑ v, V.prior v * divg (V.comp v) p) =
    log 2 * (H p - ∑ v, V.prior v * H (V.comp v)) := by
  simp only [fun v => divg_entropy (q := p) (V.comp_isPMF v), mul_sub, sum_sub_distrib]
  rw [mixture_mean V (fun x => log (p x))]
  simp only [mul_left_comm (V.prior _) (-(log 2)), ← mul_sum]
  linarith only [entropy_log (mixture_pmf V)]

end Mixtures

end
end Solution.Rounding
