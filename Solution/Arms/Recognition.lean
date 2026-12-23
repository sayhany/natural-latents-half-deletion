import Solution.Arms.Retention
import Solution.Arms.Cubic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Recovering the origin cell

Write z for the larger of the two omitted arm masses. The recognition
cost has a concave binary form. Use five chords when z is small.
When most of an arm is removed, charge its remaining dependence
outside the origin cell.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section


lemma term_chord {x y r s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r+s = 1) :
    r * term x + s * term y ≤ term (r*x+s*y) := by
  have ht := concaveOn_negMulLog.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) hr hs he
  simp only [smul_eq_mul,negMulLog_def] at ht
  simp only [term,lg_eq_log_div]
  have hl := log_pos one_lt_two
  field_simp
  linarith only [ht]

lemma chord {l x u b k c : ℝ} (hl : 0 ≤ l) (hx : l ≤ x) (hu : x ≤ u) (hb : u ≤ b)
    (hl' : k*l+c ≤ mix l (b-l)) (hu' : k*u+c ≤ mix u (b-u)) :
    k*x+c ≤ mix x (b-x) := by
  rcases (hx.trans hu).eq_or_lt with h|h
  · rwa [← hx.antisymm (hu.trans h.ge)]
  let r := (u-x)/(u-l)
  let s := (x-l)/(u-l)
  have ht := sub_pos.mpr h
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hu) ht.le
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx) ht.le
  have he : r+s = 1 := by unfold r s; field_simp; ring
  have hw : r*l+s*u = x := by unfold r s; field_simp; ring
  have hw' : r*(b-l)+s*(b-u) = b-x := by
    linarith only [hw,congrArg (fun z => z*b) he]
  have h₁ := term_chord hl (hl.trans h.le) hr hs he
  have h₂ := term_chord (sub_nonneg.mpr (h.le.trans hb)) (sub_nonneg.mpr hb) hr hs he
  rw [hw] at h₁
  rw [hw'] at h₂
  simp only [mix,add_sub_cancel] at hl' hu' ⊢
  linarith only [mul_le_mul_of_nonneg_left hl' hr,mul_le_mul_of_nonneg_left hu' hs,
    h₁,h₂,congrArg (fun t => k*t) hw,congrArg (fun t => t*c) he,congrArg (fun t => t*term b) he]

def required (m : ℕ) (u x : ℝ) :=
  if m = 2 then 0.0572-0.75*x
  else if m = 3 then 0.0595-0.817*x
  else 0.0681-0.015*u-0.73*x

def threshold (m : ℕ) : ℝ := if m ≤ 3 then 0.073 else 0.095

lemma low_price {m : ℕ} {x u score : ℝ} (hm : 2 ≤ m) (hx : 0 ≤ x) (ht : x ≤ 0.18)
    (hu : 0 ≤ u) (h₀ : basePrice x ≤ score)
    (h : x ≤ threshold m → required m u x + basePrice x ≤ score) :
    target m u ≤ score := by
  by_cases hs : m ≤ 3
  · rw [target,if_pos hs]
    rw [threshold,if_pos hs] at h
    rcases le_total x 0.073 with hl|hl
    · have he := h hl
      unfold required at he
      rcases le_total x 0.05 with hf|hf
      · have hp := price_growth hx hf
        interval_cases m <;> norm_num at he <;> linarith only [he,hp,hx,hf]
      have hp := price_step hf (by linarith only [hl])
      interval_cases m <;> norm_num at he <;> linarith only [he,hp,hl]
    rcases le_total x 0.075 with hh|hh
    · linarith only [h₀,hl,price_step (by linarith only [hl]) hh]
    rcases le_total x 0.095 with hg|hg
    · linarith only [h₀,hh,price_end hh hg]
    linarith only [h₀,price_middle hg ht]
  rw [target,if_neg hs]
  rw [threshold,if_neg hs] at h
  rcases le_total x 0.095 with he|he
  · have hi := h he
    rw [required,if_neg (show m ≠ 2 by omega),if_neg (show m ≠ 3 by omega)] at hi
    rcases le_total x 0.05 with h₁|h₁
    · linarith only [hi,price_growth hx h₁,hx]
    rcases le_total x 0.075 with h₂|h₂
    · linarith only [hi,price_step h₁ h₂,h₂]
    linarith only [hi,price_end h₂ he,he]
  linarith only [h₀,price_middle he ht,hu]

lemma hard_price {m : ℕ} {x y u inside score : ℝ} (hm : 2 ≤ m) (hu : 0 ≤ u)
    (hx : 0 ≤ x) (ha : x ≤ a) (hy : x ≤ y) (ht : 0 ≤ inside)
    (hi : ∀ {r c : ℝ}, validTangent m r c →
      8*r*(c-0.786*(a-x)+(a-x)^2) ≤ log 2 * inside)
    (hscore : inside + (mix x (q+y) - mix x q) + mix (a-x) (q+x) ≤ score)
    (hout : x ≤ threshold m →
      required m u x + (mix x (q+y) - mix x q) + mix (a-x) (q+x) ≤ score) :
    target m u ≤ score := by
  have hp := diagonal_le hx hy
  rcases le_total x 0.18 with hx'|hx'
  · apply low_price hm hx hx' hu
    · unfold basePrice
      linarith only [hp,ht,hscore]
    intro he
    unfold basePrice
    linarith only [hp,hout he]
  have hz : 0 ≤ a-x := sub_nonneg.mpr ha
  have hu' : a-x ≤ 0.21 := by unfold a; linarith only [hx']
  have hD := diag_bound.trans (diagonal_slope hx ha)
  have hl := mul_le_mul_of_nonneg_right (show log 2 ≤ 0.69315 by linarith only [log_two_lt_d9]) ht
  rw [show q+x = a+q-(a-x) by ring] at hscore
  have hlimit : target m u ≤ if m = 3 then (0.63265 : ℝ) else 0.645 := by
    unfold target
    by_cases he : m = 3
    · subst m; norm_num
    rw [if_neg he]
    split <;> linarith only [hu]
  apply hlimit.trans
  rcases le_total (a-x) 0.03 with h₁|h₁
  · have hr := chord (k := 5.75) (c := 0) (b := a+q) le_rfl hz h₁
      (by norm_num [q,a]) (by simp [mix_zero]) (by linarith only [price1])
    have he := hi (first_tangent m)
    split_ifs at he ⊢ <;> linarith only [hr,hp,hD,hscore,hl,he,hz,h₁,sq_nonneg (a-x)]
  rcases le_total (a-x) 0.065 with h₂|h₂
  · have hr := chord (k := 3.6) (c := 0.0645) (b := a+q) (by norm_num) h₁ h₂
      (by norm_num [q,a]) (by linarith only [price1]) (by linarith only [price2])
    have he := hi (middle_tangent m)
    split_ifs at he ⊢ <;> linarith only [hr,hp,hD,hscore,hl,he,h₁,h₂,sq_nonneg (a-x-0.0475)]
  rcases le_total (a-x) 0.1 with h₃|h₃
  · have hr := chord (k := 2.69) (c := 0.12365) (b := a+q) (by norm_num) h₂ h₃
      (by norm_num [q,a]) (by linarith only [price2]) (by linarith only [price3])
    have he := hi (last_tangent m)
    split_ifs at he ⊢ <;> linarith only [hr,hp,hD,hscore,hl,he,h₂,h₃,sq_nonneg (a-x-0.0825)]
  rcases le_total (a-x) 0.12 with h₄|h₄
  · have hr := chord (k := 2.19) (c := 0.17365) (b := a+q) (by norm_num) h₃ h₄
      (by norm_num [q,a]) (by linarith only [price3]) (by linarith only [price5])
    have he := hi (final_tangent m)
    split_ifs at he ⊢ <;> linarith only [hr,hp,hD,hscore,hl,he,h₃,h₄,sq_nonneg (a-x-0.105)]
  have hr := chord (k := 1.43) (c := 0.264) (b := a+q) (by norm_num) h₄ hu'
    (by norm_num [q,a]) (by linarith only [price5]) (by linarith only [price4])
  split <;> linarith only [hr,hp,hD,ht,hscore]

end
end Solution.Arms
