import Solution.Spectrum.Power
import Solution.Spectrum.Approximation

/-!
# A quadratic that pays for both regions

At threshold L ≥ 8 this quadratic has sufficient ninth power
on either side of the threshold. With L = 2/(1-c), the coefficient
of the squared error fits the improved residual estimate.
-/

namespace Solution.Spectrum
open stoch_to_det Finset Real Rounding
noncomputable section

def factorPrice (L : ℝ) := L/2 - 3/16
def capped (L a b : ℝ) :=
  a^2 + 23/9*a*(b-a) + factorPrice L*(b-a)^2

lemma price_lower {L : ℝ} (hL : 8 ≤ L) : 19/5 ≤ factorPrice L := by
  unfold factorPrice
  linarith

lemma cap_basic {L a b : ℝ} (hL : 8 ≤ L) :
    0 ≤ a^2+23/9*a*(b-a)+19/5*(b-a)^2 ∧
    a^2+23/9*a*(b-a)+19/5*(b-a)^2 ≤ capped L a b := by
  constructor
  · linarith only [sq_nonneg (a + 23/18*(b-a)),sq_nonneg (b-a)]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (price_lower hL) (sq_nonneg _)) _

lemma cap_large {L a b : ℝ} (hL : 8 ≤ L) (ha : 0 ≤ a) (hb : L*a ≤ b) :
    major L * b^2 ≤ capped L a b := by
  have ht : 0 ≤ L*(factorPrice L - major L) - (2*factorPrice L - 23/9) := by
    unfold factorPrice major
    linarith only [sq_nonneg (L-8),hL]
  have hu : 0 ≤ b := (mul_nonneg (by linarith) ha).trans hb
  have hh := price_lower hL
  apply le_of_mul_le_mul_left _ (show 0 < L by linarith)
  unfold capped
  linarith only [mul_nonneg ht (sq_nonneg b),
    mul_nonneg (show 0 ≤ 2*factorPrice L - 23/9 by linarith) (mul_nonneg (sub_nonneg.mpr hb) hu),
    mul_nonneg (show 0 ≤ 1-23/9+factorPrice L by linarith)
      (mul_nonneg (by linarith : 0 ≤ L) (sq_nonneg a))]

lemma cap_above {L a b : ℝ} (hL : 8 ≤ L) (ha : 0 ≤ a) (hb : L*a ≤ b) :
    L^5*b^18 ≤ (capped L a b)^9 := by
  have hm : 0 ≤ major L := by unfold major; linarith
  apply le_trans (mul_le_mul_of_nonneg_right (major_pow hL) (by positivity : 0 ≤ b^18))
  rw [show b^18 = (b^2)^9 by ring,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (cap_large hL ha hb) _

lemma cap_below {L a b : ℝ} (hL : 8 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : b ≤ L*a) :
    b^23 ≤ (capped L a b)^9*a^5 := by
  rcases ha.eq_or_lt with e|e
  · simp [← e,show b = 0 by rw [← e,mul_zero] at hc; exact le_antisymm hc hb]
  let x := b/a
  have hx : 0 ≤ x := by unfold x; positivity
  have he : x*a = b := div_mul_cancel₀ _ e.ne'
  have hu : x ≤ L := (div_le_iff₀ e).mpr hc
  rcases le_total x 8 with h|h
  · have ht := mul_le_mul_of_nonneg_right (ninth hx h) (by positivity : 0 ≤ a^23)
    rw [← mul_pow,he] at ht
    obtain ⟨h₁,h₂⟩ := cap_basic (a := a) (b := b) hL
    apply ht.trans
    have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁ h₂ 9) (by positivity : 0 ≤ a^5)
    apply le_trans _ hm
    rw [← he]
    exact le_of_eq (by ring)
  have ht := mul_le_mul_of_nonneg_right (cap_above h ha he.le) (by positivity : 0 ≤ a^5)
  have hm : capped x a b ≤ capped L a b := by
    unfold capped factorPrice
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) _
  have hn := (cap_basic (a := a) (b := b) h).1.trans (cap_basic h).2
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hm 9) (by positivity : 0 ≤ a^5))
  apply le_trans _ ht
  rw [← he]
  exact le_of_eq (by ring)

lemma choose_cap {d : ℝ} (hd : 0 < d) (h : d ≤ 1/4) :
    ∃ L : ℝ, 8 ≤ L ∧ L*d = 2 ∧
      (1-d)^2 + factorPrice L*(2*d^2*(1-d/3)) ≤ 1 := by
  let L := 2/d
  have he : L*d = 2 := div_mul_cancel₀ _ hd.ne'
  refine ⟨L,le_of_mul_le_mul_right (by linarith) hd,he,?_⟩
  unfold factorPrice
  linarith only [congrArg (· * d) he,congrArg (· * d^2) he,
    mul_nonneg (sq_nonneg d) (sub_nonneg.mpr h),sq_nonneg d]

end
end Solution.Spectrum
