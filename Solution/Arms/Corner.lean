import Solution.Arms.Tangent
import Solution.Coupling.Directed

/-!
# Mutual information with an empty corner

If the binary table has weights j, x, y, 0 then its information,
in natural units, is at least 2xy/(2j+x+y). Differentiate in x
and use the logarithmic mean bound.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section


lemma corner_derivative {j y s : ℝ} (hj : 0 < j) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    0 ≤ log (j+s+y) - log (j+s) -
      2*y*(2*j+y)/(2*j+s+y)^2 := by
  have hm := Coupling.log_mean (show 0 < j+s by positivity)
    (show j+s ≤ j+s+y by linarith)
  have ht : 2*y/(2*j+2*s+y) ≤ log (j+s+y) - log (j+s) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hm]
  apply sub_nonneg.mpr
  apply le_trans _ ht
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg hy (sq_nonneg s)]

lemma corner_value {j x y : ℝ} (hj : 0 < j) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*x*y/(2*j+x+y) ≤ log 2 * (term (j+x) + term (j+y) - term j - term (j+x+y)) := by
  let f := fun s : ℝ => log 2 * (term (j+s) + term (j+y) - term j - term (j+s+y)) -
    2*s*y/(2*j+s+y)
  have h : f 0 ≤ f x := by
    apply increasing hx f
    intro s hs _
    have h₁ := (dterm (show 0 < j+s by positivity)).comp s ((hasDerivAt_id' s).const_add j)
    have h₂ := (dterm (show 0 < j+s+y by positivity)).comp s
      (((hasDerivAt_id' s).const_add j).add_const y)
    have hd := (((((h₁.add_const (term (j+y))).sub_const (term j)).sub h₂).const_mul (log 2))).sub
      ((((hasDerivAt_id' s).const_mul 2).mul_const y).div
        (((hasDerivAt_id' s).const_add (2*j)).add_const y) (by positivity))
    refine ⟨_,hd,?_⟩
    have ht := log_pos one_lt_two
    apply (corner_derivative hj hy hs).trans_eq
    field_simp
    ring
  simp only [f,add_zero,mul_zero,zero_mul,zero_div,sub_zero] at h
  linarith only [h]

lemma corner_info {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : IsFinMeas p) (U V : Ω → Bool)
    (he : table U V p false false = 0) (hj : 0 < table U V p true true) :
    let j := table U V p true true
    let x := table U V p true false
    let y := table U V p false true
    2*x*y/(2*j+x+y) ≤ log 2 * MI U V p := by
  dsimp only
  apply (corner_value hj (show 0 ≤ table U V p true false from isFinMeas_push hp _)
    (show 0 ≤ table U V p false true from isFinMeas_push hp _)).trans_eq
  rw [info_eq U V hp,he]
  simp only [mix,add_zero,term_zero]
  rw [show table U V p true true + table U V p false true + table U V p true false =
      table U V p true true + table U V p true false + table U V p false true from add_right_comm ..]
  ring
end
end Solution.Arms
