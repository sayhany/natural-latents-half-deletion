import Solution.Rounding.Switch
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# From a comparison of partitions to an exponential moment

Offer an additional product with odds t against the fitted cells. The
expected positive log improvement is at most twice log(1+t). Summing
this bound along geometric scales controls an exponential moment of
one quarter the log improvement, even on very small sets.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

lemma exp_step (x : ℝ) :
    max (exp x - 1) 0 ≤ 3 / 2 * max x 0 + 2 * max (exp (x - log 2) - 1) 0 := by
  have h₀ := le_max_right x 0
  have h₁ := le_max_right (exp (x - log 2) - 1) 0
  have h₂ := le_max_left x 0
  refine max_le ?_ (by linarith)
  rcases le_total x 0 with h|h
  · linarith only [exp_le_one_iff.mpr h, h₀, h₁]
  rcases le_total x (log 2) with ht|ht
  · have hl : 0 < log 2 := log_pos one_lt_two
    have he := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (log 2))
      (sub_nonneg.mpr ((div_le_one hl).mpr ht)) (div_nonneg h hl.le) (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hl.ne', exp_zero,
      exp_log (by norm_num : (0:ℝ) < 2)] at he
    have hh : x / log 2 ≤ 3 / 2 * x := by
      rw [div_le_iff₀ hl]
      linarith only [mul_le_mul_of_nonneg_left log_two_gt_d9.le h, h]
    linarith only [he, hh, h₂, h₁]
  · have he := le_max_left (exp (x - log 2) - 1) 0
    rw [exp_sub, exp_log (by norm_num : (0:ℝ) < 2)] at he ⊢
    linarith only [he, ht, h₂, log_two_gt_d9]

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p q : Words n α → ℝ} {g : Words n α → Words n α}

def gain (p q : Words n α → ℝ) (g : Words n α → Words n α) (t : ℝ) (x : Words n α) :=
  if prodLaw q x = 0 then 0 else (log (prodLaw q x) - profile p g x + 2 * log t) / 4

def excess (p q : Words n α → ℝ) (g : Words n α → Words n α) (t : ℝ) :=
  ∑ x, p x * max (exp (gain p q g t x) - 1) 0

lemma gain_scale {t : ℝ} (ht : 0 < t) (x : Words n α) (hx : prodLaw q x ≠ 0) :
    gain p q g (t / 4) x = gain p q g t x - log 2 := by
  rw [gain, gain, if_neg hx, if_neg hx, log_div ht.ne' (by norm_num),
    show log 4 = 2 * log 2 by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num]
  ring

variable [Inhabited α]

lemma gain_mean (hp : IsPMF p) (hg : Optimal p g) (hq : IsPMF q) {t : ℝ} (ht : 0 < t) :
    ∑ x, p x * max (gain p q g t x) 0 ≤ log (1+t) / 2 := by
  let a := t / (1+t)
  let r := fun x => if 0 < gain p q g t x then p x else 0
  have hr (x : Words n α) : 0 ≤ r x := by unfold r; split; exact hp.nonneg x; exact le_rfl
  have hs : AbsCont r (prodLaw q) := by
    intro x hx
    simp [r, gain, hx]
  have hb (x : Words n α) : r x ≤ 1 * p x := by
    rw [one_mul]
    unfold r
    split
    · exact le_rfl
    · exact hp.nonneg x
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h := switch hp hg (marg_pmf hq) hr hs zero_le_one hb ha ha'
  have hw : toll a = -2 * log t + 2 * log (1+t) := by
    unfold toll a
    rw [log_div ht.ne' (by positivity)]
    ring
  have hw' : toll (1-a) = 2 * log (1+t) := by
    rw [toll, show 1-a = (1+t)⁻¹ by unfold a; field_simp; ring, log_inv]
    ring
  rw [hw, hw'] at h
  have he (x : Words n α) : p x * max (gain p q g t x) 0 =
      (r x * (log (prodLaw q x) - profile p g x) + r x * (2 * log t)) / 4 := by
    unfold r
    by_cases hx : 0 < gain p q g t x
    · have hz : prodLaw q x ≠ 0 := by intro hz; simp [gain, hz] at hx
      rw [if_pos hx, max_eq_left hx.le, gain, if_neg hz]
      ring
    · rw [if_neg hx, max_eq_right (le_of_not_gt hx)]
      ring
  simp_rw [he]
  rw [← sum_div, sum_add_distrib, ← sum_mul]
  unfold prodLaw at *
  linarith only [h]

lemma excess_step (hp : IsPMF p) (hg : Optimal p g) (hq : IsPMF q) {t : ℝ} (ht : 0 < t) :
    excess p q g t ≤ 3 / 4 * log (1+t) + 2 * excess p q g (t/4) := by
  have he (x : Words n α) : max (exp (gain p q g t x) - 1) 0 ≤
      3 / 2 * max (gain p q g t x) 0 + 2 * max (exp (gain p q g (t/4) x) - 1) 0 := by
    by_cases hx : prodLaw q x = 0
    · simp [gain, hx]
    rw [gain_scale ht x hx]
    exact exp_step _
  have hh := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (he x) (hp.nonneg x)
  simp only [mul_add, mul_left_comm (p _) (3 / 2 : ℝ), mul_left_comm (p _) (2:ℝ),
    sum_add_distrib, ← mul_sum] at hh
  unfold excess
  linarith only [hh, gain_mean hp hg hq ht]

lemma excess_bound (hp : IsPMF p) (hg : Optimal p g) (hq : IsPMF q) {t : ℝ} (ht : 0 < t) :
    excess p q g t ≤ 3 / 2 * t := by
  obtain ⟨x, _, hx⟩ := exists_max_image univ (gain p q g t) univ_nonempty
  have h₂ : 0 < log 2 := log_pos one_lt_two
  obtain ⟨k,hk⟩ := exists_nat_gt (gain p q g t x / log 2)
  have hcap (y : Words n α) : gain p q g t y ≤ (k:ℝ) * log 2 :=
    (hx y (mem_univ y)).trans ((div_lt_iff₀ h₂).mp hk).le
  clear hk hx
  induction k generalizing t with
  | zero =>
    have hz (y : Words n α) : max (exp (gain p q g t y) - 1) 0 = 0 := by
      apply max_eq_right
      exact sub_nonpos.mpr (exp_le_one_iff.mpr (by simpa using hcap y))
    simp only [excess, hz, mul_zero, sum_const_zero]
    positivity
  | succ k ih =>
    have he (y : Words n α) : gain p q g (t/4) y ≤ (k:ℝ) * log 2 := by
      by_cases hz : prodLaw q y = 0
      · rw [gain, if_pos hz]; positivity
      rw [gain_scale ht y hz]
      have h := hcap y
      push_cast at h
      linarith
    linarith only [excess_step hp hg hq ht, ih (by positivity) he,
      log_le_sub_one_of_pos (by positivity : 0 < 1+t)]

lemma gain_exp (hp : IsPMF p) (hg : Optimal p g) (hq : IsPMF q) :
    ∑ x, p x * exp (gain p q g 1 x) ≤ exp 1 := by
  have he := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left
    (le_max_left (exp (gain p q g 1 x) - 1) 0) (hp.nonneg x)
  rw [show (∑ x, p x * (exp (gain p q g 1 x) - 1)) =
    (∑ x, p x * exp (gain p q g 1 x)) - 1 by
      simp only [mul_sub, mul_one, sum_sub_distrib, one hp]] at he
  change _ ≤ excess p q g 1 at he
  linarith only [he, excess_bound hp hg hq zero_lt_one, exp_one_gt_d9]

omit [Inhabited α] in
lemma gain_eq (hq : IsPMF q) (p : Words n α → ℝ) (g : Words n α → Words n α)
    (t : ℝ) (x : Words n α) :
    q x * gain p q g t x = (q x * (log (prodLaw q x) - profile p g x) +
      q x * (2 * log t)) / 4 := by
  unfold gain
  split
  · rename_i h; simp [prod_supp hq x h]
  ring

lemma layers (hp : IsPMF p) (hg : Optimal p g) (hq : IsPMF q) (h : AbsCont q p)
    {t : ℝ} (ht : 0 < t) (E : Finset (Words n α)) :
    ∑ x ∈ E, q x * (log (prodLaw q x) - profile p g x) ≤
      2 * (-log t) * prob q E + 4 * divg q p + 6 * t := by
  have he (x : Words n α) : (if x ∈ E then q x * gain p q g t x else 0) ≤
      δ (q x) (p x) + p x * max (exp (gain p q g t x) - 1) 0 := by
    split
    · exact (scalar_var (hq.nonneg x) (hp.nonneg x) (h x) _).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (hp.nonneg x)) _)
    · exact add_nonneg (δ_nonneg (hq.nonneg x) (hp.nonneg x) (h x))
        (mul_nonneg (hp.nonneg x) (le_max_right _ _))
  have hh := sum_le_sum (s := univ) fun x _ => he x
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_add_distrib, sum_δ hq hp] at hh
  change _ ≤ divg q p + excess p q g t at hh
  simp only [gain_eq hq, ← sum_div, sum_add_distrib, ← sum_mul] at hh
  unfold prob
  linarith only [hh, excess_bound hp hg hq ht]

end
end Solution.Rounding
