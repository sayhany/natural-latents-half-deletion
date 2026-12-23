import Solution.Arms.Origin
import Solution.Coupling.Directed

/-!
# Price for small retained masses

As x increases from zero, the sum of the diagonal information and
the recognition cost initially grows at rate at least 4/5. Its
derivative stays nonnegative until x reaches 0.18.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section


def basePrice (x : ℝ) := diagonal q x + mix (a-x) (q+x)

lemma price_derivative {x : ℝ} (hx : 0 ≤ x) (ha : x < a) :
    HasDerivAt basePrice
      ((log ((a-x)*(q+2*x)^2) - log ((q+x)^3))/log 2) x := by
  have hq := positive
  have h₀ := sub_pos.mpr ha
  have h₁ : 0 < q+x := by positivity
  have h₂ : 0 < q+2*x := by positivity
  have hd := ((((dterm h₁).comp x ((hasDerivAt_id' x).const_add q)).const_mul 3).add
    ((dterm h₀).comp x ((hasDerivAt_id' x).const_sub a))).sub
      ((dterm h₂).comp x (((hasDerivAt_id' x).const_mul 2).const_add q))
  have he : basePrice = fun s => 3*term (q+s) + term (a-s) - term (q+2*s) - term q - term (a+q) := by
    funext s
    rw [basePrice,diagonal,mix,show a-s+(q+s) = a+q by ring]
    ring
  rw [he,log_mul h₀.ne' (pow_ne_zero _ h₂.ne'),log_pow,log_pow]
  push_cast
  convert (hd.sub_const (term q)).sub_const (term (a+q)) using 1
  all_goals first | rfl | ring

lemma price_line {l u k d : ℝ} (hl : 0 ≤ l) (h : l ≤ u) (hu : u < a)
    (hk : 0 < k) (hd : d * log 2 ≤ log k)
    (hr : ∀ s : ℝ, 0 ≤ s → s ≤ u → k*(q+s)^3 ≤ (a-s)*(q+2*s)^2) :
    basePrice l + d*(u-l) ≤ basePrice u := by
  have h₀ : basePrice l - d*l ≤ basePrice u - d*u := by
    apply increasing h (fun s => basePrice s - d*s)
    intro s hs he
    have hp := hl.trans hs
    have hq := positive
    have ht := log_le_log (by positivity) (hr s hp he)
    rw [log_mul hk.ne' (by positivity)] at ht
    refine ⟨_,(price_derivative hp (he.trans_lt hu)).sub ((hasDerivAt_id' s).const_mul d),?_⟩
    rw [sub_nonneg,le_div_iff₀ (log_pos one_lt_two)]
    linarith only [hd,ht]
  linarith only [h₀]

lemma price_growth {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.05) :
    0.57695 + 0.8*x ≤ basePrice x := by
  have h₁ : 0.8*log 2 ≤ log (7/4) := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2^4) (by norm_num : (2:ℝ)^4 ≤ (7/4)^5)
    rw [log_pow,log_pow] at h
    norm_num at h
    linarith only [h]
  have h := price_line le_rfl hx (by unfold a; linarith only [hu]) (by norm_num) h₁
  have he : basePrice 0 = mix q a := by
    simp only [basePrice,diagonal,add_zero,sub_zero,mul_zero,mix_symm a q]
    ring
  rw [he,sub_zero] at h
  apply (add_le_add_left lump_bound _).trans
  apply h
  intro s hs ht
  have h₂ := mul_le_mul_of_nonneg_right (ht.trans hu) hs
  have h₃ := mul_le_mul_of_nonneg_right (ht.trans hu) (sq_nonneg s)
  unfold q a
  linarith only [ht,hu,h₂,h₃]

lemma price_step {x : ℝ} (hl : 0.05 ≤ x) (hu : x ≤ 0.075) :
    0.58195 + 0.7*x ≤ basePrice x := by
  have h₁ : 0.7*log 2 ≤ log (163/100) := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2^7) (by norm_num : (2:ℝ)^7 ≤ (163/100)^10)
    rw [log_pow,log_pow] at h
    norm_num at h
    linarith only [h]
  apply le_trans _ (price_line (by norm_num) hl (by unfold a; linarith only [hu])
    (by norm_num) h₁ ?_)
  · linarith only [price_growth (by norm_num) le_rfl]
  intro s hs ht
  have h₂ := mul_le_mul_of_nonneg_right (ht.trans hu) hs
  have h₃ := mul_le_mul_of_nonneg_right (ht.trans hu) (sq_nonneg s)
  unfold q a
  linarith only [ht,hu,h₂,h₃]

lemma price_end {x : ℝ} (hl : 0.075 ≤ x) (hu : x ≤ 0.095) :
    0.58945 + 0.6*x ≤ basePrice x := by
  have h₁ : 0.6*log 2 ≤ log (31/20) := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2^3) (by norm_num : (2:ℝ)^3 ≤ (31/20)^5)
    rw [log_pow,log_pow] at h
    norm_num at h
    linarith only [h]
  apply le_trans _ (price_line (by norm_num) hl (by unfold a; linarith only [hu])
    (by norm_num) h₁ ?_)
  · linarith only [price_step (by norm_num) le_rfl]
  intro s hs ht
  have h₂ := mul_le_mul_of_nonneg_right (ht.trans hu) hs
  have h₃ := mul_le_mul_of_nonneg_right (ht.trans hu) (sq_nonneg s)
  unfold q a
  linarith only [ht,hu,h₂,h₃]

lemma price_middle {x : ℝ} (hl : 0.095 ≤ x) (hu : x ≤ 0.18) : 0.64645 ≤ basePrice x := by
  apply le_trans _ (price_line (by norm_num) hl (by unfold a; linarith only [hu]) zero_lt_one
    (by rw [log_one,zero_mul] : (0:ℝ)*log 2 ≤ log 1) ?_)
  · linarith only [price_end (by norm_num) le_rfl]
  intro s hs ht
  have h₂ := mul_le_mul_of_nonneg_right (ht.trans hu) hs
  have h₃ := mul_le_mul_of_nonneg_right (ht.trans hu) (sq_nonneg s)
  unfold q a
  linarith only [ht,hu,h₂,h₃]

end
end Solution.Arms
