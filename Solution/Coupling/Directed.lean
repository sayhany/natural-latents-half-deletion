import Solution.Rounding.Divergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A scalar inequality for clipping

For relative entropy of masses use the cheaper direction, from
the smaller number to the larger one. An extra product in the
inequality becomes a nonnegative square upon averaging over two
independent copies.
-/

namespace Solution.Coupling
open Finset Real Rounding
noncomputable section

lemma log_mean {x z : ℝ} (hx : 0 < x) (hz : x ≤ z) :
    2 * (z-x) ≤ (x+z)*(log z - log x) := by
  let f := fun t : ℝ => (x+t)*(log t - log x) - 2*(t-x)
  have h (t : ℝ) (ht : t ∈ Set.Ici x) : ∃ d, HasDerivAt f d t ∧ 0 ≤ d := by
    have hu := hx.trans_le ht
    have hd := (((hasDerivAt_id' t).const_add x).mul
      ((hasDerivAt_log hu.ne').sub_const (log x))).sub
        (((hasDerivAt_id' t).sub_const x).const_mul 2)
    refine ⟨_,hd,?_⟩
    have hl := log_le_sub_one_of_pos (div_pos hx hu)
    rw [log_div hx.ne' hu.ne'] at hl
    field_simp at hl ⊢
    linarith only [hl]
  have hm : MonotoneOn f (Set.Ici x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro t ht
      obtain ⟨_,hd,_⟩ := h t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,hd,_⟩ := h t (interior_subset ht)
      exact hd.differentiableAt.differentiableWithinAt
    intro t ht
    obtain ⟨_,hd,hn⟩ := h t (interior_subset ht)
    rwa [hd.deriv]
  have he := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  simpa [f,sub_nonneg] using he

def offset (z x : ℝ) := if x ≤ z then (x-z)/z else log x - log z

lemma offset_le {z y : ℝ} (hz : 0 < z) (hy : 0 < y) :
    log y - log z ≤ offset z y := by
  unfold offset
  split
  · have h := log_le_sub_one_of_pos (div_pos hy hz)
    rw [log_div hy.ne' hz.ne'] at h
    rwa [sub_div,div_self hz.ne']
  exact le_rfl

lemma from_below {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ z) :
    δ x y + z * offset z x * offset z y ≤ δ z x + δ z y := by
  have hz := hx.trans_le h
  have he : z * offset z x = x-z := by
    rw [offset,if_pos h,mul_div_cancel₀ _ hz.ne']
  rw [he]
  unfold δ
  linarith only [log_mean hx h,
    mul_le_mul_of_nonpos_left (offset_le hz hy) (sub_nonpos.mpr h)]

lemma from_above {x y z : ℝ} (hz : 0 < z) (h : z < x) (hy : x ≤ y) :
    δ x y + z * offset z x * offset z y ≤ δ z x + δ z y := by
  have hx := hz.trans h
  have ht := log_le_log hz h.le
  have ht' := log_le_log hx hy
  have hs := sum_le_exp_of_nonneg (sub_nonneg.mpr ht) 3
  rw [exp_sub,exp_log hx,exp_log hz] at hs
  norm_num [sum_range_succ,Nat.factorial] at hs
  have hl := log_le_sub_one_of_pos (div_pos hx hz)
  rw [log_div hx.ne' hz.ne'] at hl
  field_simp at hs hl
  rw [offset,if_neg h.not_ge,offset,if_neg (h.trans_le hy).not_ge]
  unfold δ
  linarith only [hs,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr ht')]

def toll (x y : ℝ) := δ (min x y) y

lemma directed {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : x = 0 → z = 0) (hb : y = 0 → z = 0) (hxy : x ≤ y) :
    toll x y + toll y x + z * offset z x * offset z y ≤ δ z x + δ z y := by
  have h : toll y x = 0 := by simp [toll,min_eq_right hxy,δ]
  rw [h,add_zero,toll,min_eq_left hxy]
  rcases hz.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,add_zero]
    rcases hx.eq_or_lt with h|h
    · simp [← h,δ]
    unfold δ
    linarith only [mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr (log_le_log h hxy)),hx]
  have hx' := hx.lt_of_ne (fun e => h.ne' (ha e.symm))
  have hy' := hy.lt_of_ne (fun e => h.ne' (hb e.symm))
  rcases le_or_gt x z with e|e
  · exact from_below hx' hy' e
  exact from_above h e hxy

end
end Solution.Coupling
