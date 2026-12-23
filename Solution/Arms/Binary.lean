import Solution.Scores
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Binary entropy with arbitrary total mass

The two weights need not sum to one. We will use this function for
both a code on an ambiguous survivor and the posterior on a latent.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

def term (a : ℝ) := -(a * lg a)

def mix (x y : ℝ) := term x + term y - term (x+y)

lemma mix_symm (x y : ℝ) : mix x y = mix y x := by
  unfold mix
  rw [add_comm x y,add_comm (term x)]

lemma term_zero : term 0 = 0 := by simp [term]

lemma mix_zero (y : ℝ) : mix 0 y = 0 := by simp [mix,term_zero]

lemma term_scale (a b : ℝ) : term (a*b) = a * term b + b * term a := by
  by_cases ha : a = 0
  · simp [ha,term_zero]
  by_cases hb : b = 0
  · simp [hb,term_zero]
  simp only [term,lg_eq_log_div,log_mul ha hb]
  ring

lemma mix_scale (a x y : ℝ) : mix (a*x) (a*y) = a * mix x y := by
  rw [mix,← mul_add,term_scale,term_scale,term_scale,mix]
  ring

lemma equal_mix (x : ℝ) : mix x x = 2*x := by
  have ht : term 2 = -2 := by
    rw [term,lg_eq_log_div,div_self (log_pos one_lt_two).ne',mul_one]
  rw [mix,← two_mul x,term_scale,ht]
  ring

lemma increasing {u v : ℝ} (huv : u ≤ v) (f : ℝ → ℝ)
    (h : ∀ t, u ≤ t → t ≤ v → ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) : f u ≤ f v := by
  have ht (x) (hx : x ∈ Set.Icc u v) : DifferentiableAt ℝ f x := by
    obtain ⟨_,hd,_⟩ := h x hx.1 hx.2
    exact hd.differentiableAt
  have hs : MonotoneOn f (Set.Icc u v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
    · exact fun x hx => (ht x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (ht x (interior_subset hx)).differentiableWithinAt
    intro x hx
    have hl := interior_subset hx
    obtain ⟨d,hd,hn⟩ := h x hl.1 hl.2
    exact hd.deriv.symm ▸ hn
  exact hs (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) huv

lemma dterm {t : ℝ} (ht : 0 < t) :
    HasDerivAt term (-(log t + 1) / log 2) t := by
  have hd := (((hasDerivAt_id' t).mul (hasDerivAt_log ht.ne')).neg).div_const (log 2)
  rw [mul_inv_cancel₀ ht.ne',one_mul] at hd
  have he : term = fun x => -(x * log x) / log 2 := by
    funext x
    rw [term,lg_eq_log_div,← mul_div_assoc,← neg_div]
  rw [he]
  exact hd

lemma mix_mono {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : y ≤ z) :
    mix x y ≤ mix x z := by
  apply increasing hz (mix x)
  intro t ht _
  have h := hy.trans_le ht
  have hsum := add_pos_of_nonneg_of_pos hx h
  have hd := ((dterm h).const_add (term x)).sub
    ((dterm hsum).comp t ((hasDerivAt_id' t).const_add x))
  refine ⟨_,hd,?_⟩
  rw [mul_one,← sub_div]
  exact div_nonneg (by linarith only [log_le_log h (le_add_of_nonneg_left hx)]) (log_pos one_lt_two).le

lemma middle_mix {u v z : ℝ} (hu : 0 < u) (hv : u ≤ v) (hw : u ≤ z - v) :
    mix u (z-u) ≤ mix v (z-v) := by
  have h {b : ℝ} (hb : u ≤ b) (h' : b ≤ z-b) : mix u (z-u) ≤ mix b (z-b) := by
    have he : term u + term (z-u) ≤ term b + term (z-b) := by
      apply increasing hb (fun x => term x + term (z-x))
      intro t ht ht'
      have ht₀ := hu.trans_le ht
      have hl : t ≤ z-t := by linarith only [ht',h']
      have hd := (dterm ht₀).add ((dterm (ht₀.trans_le hl)).comp t ((hasDerivAt_id' t).const_sub z))
      refine ⟨_,hd,?_⟩
      rw [mul_neg,mul_one,← sub_eq_add_neg,← sub_div]
      exact div_nonneg (by linarith only [log_le_log ht₀ hl]) (log_pos one_lt_two).le
    simp only [mix,add_sub_cancel]
    exact sub_le_sub he le_rfl
  rcases le_total v (z-v) with hs|hs
  · exact h hv hs
  have hi := h hw (by linarith only [hs])
  rw [sub_sub_cancel,mix_symm (z-v) v] at hi
  exact hi

end
end Solution.Arms
