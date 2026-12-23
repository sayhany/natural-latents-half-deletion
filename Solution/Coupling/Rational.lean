import Solution.Coupling.Directed

/-!
# A rational minorant of relative entropy

The quadratic term uses the denominator (x + 2)/3. Retaining a
fourth order term as well allows a correction when the probability
measure used for ordering differs from that denominator.
-/

namespace Solution.Coupling.Ordered
open stoch_to_det Finset Real
open Rounding (δ)
noncomputable section

def surplus (x : ℝ) := 2*(x*log x - x + 1) -
  3*(x-1)^2*(19*x^2+34*x+37)/(2*(x+2)^2*(7*x+8))

def slope (x : ℝ) := 2*log x -
  3*(x-1)*(133*x^4+1235*x^3+2391*x^2+2591*x+1750)/(2*(x+2)^3*(7*x+8)^2)

set_option maxHeartbeats 1000000 in
lemma first_deriv {x : ℝ} (h : 0 < x) : HasDerivAt surplus (slope x) x := by
  have id' := hasDerivAt_id' x
  have d := (id'.add_const 2)
  have e := (id'.const_mul 7).add_const 8
  have f := ((((id'.pow 2).const_mul 19).add (id'.const_mul 34)).add_const 37)
  have top := ((((id'.sub_const 1).pow 2).const_mul 3).mul f)
  have bot := (((d.pow 2).const_mul 2).mul e)
  have ht := ((((id'.mul (hasDerivAt_log h.ne')).sub id').add_const 1).const_mul 2).sub
    (top.div bot (by change 2*(x+2)^2*(7*x+8) ≠ 0; positivity))
  convert! ht using 1
  unfold slope
  simp only [Pi.pow_apply,Pi.add_apply,Pi.mul_apply]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
lemma second_deriv {x : ℝ} (h : 0 < x) : HasDerivAt slope
    (2*(x-1)^4*(343*x^3+5292*x^2+12498*x+8192)/(x*(x+2)^4*(7*x+8)^3)) x := by
  have id' := hasDerivAt_id' x
  have d := id'.add_const 2
  have e := (id'.const_mul 7).add_const 8
  have f := ((((((id'.pow 4).const_mul 133).add ((id'.pow 3).const_mul 1235)).add
    ((id'.pow 2).const_mul 2391)).add (id'.const_mul 2591)).add_const 1750)
  have top := (((id'.sub_const 1).const_mul 3).mul f)
  have bot := (((d.pow 3).const_mul 2).mul (e.pow 2))
  have ht := ((hasDerivAt_log h.ne').const_mul 2).sub (top.div bot (by change 2*(x+2)^3*(7*x+8)^2 ≠ 0; positivity))
  convert! ht using 1
  simp only [Pi.pow_apply,Pi.add_apply,Pi.mul_apply]
  field_simp
  ring

lemma increasing {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (h : ∀ t, a ≤ t → t ≤ b → ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) : f a ≤ f b := by
  have ht (x) (hx : x ∈ Set.Icc a b) : DifferentiableAt ℝ f x := by
    obtain ⟨_,hd,_⟩ := h x hx.1 hx.2
    exact hd.differentiableAt
  have hs : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (ht x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (ht x (interior_subset hx)).differentiableWithinAt
    intro x hx
    have hl := interior_subset hx
    obtain ⟨d,hd,hn⟩ := h x hl.1 hl.2
    exact hd.deriv.symm ▸ hn
  exact hs (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

lemma slope_mono {x y : ℝ} (h : 0 < x) (ht : x ≤ y) : slope x ≤ slope y := by
  apply increasing ht slope
  intro t hl _
  have hp := h.trans_le hl
  exact ⟨_,second_deriv hp,by positivity⟩

lemma surplus_nn {x : ℝ} (h : 0 < x) : 0 ≤ surplus x := by
  have he : surplus 1 = 0 := by simp [surplus]
  have he' : slope 1 = 0 := by simp [slope]
  rcases le_total 1 x with h₁|h₁
  · rw [← he]
    exact increasing h₁ surplus fun _ ht _ =>
      ⟨_,first_deriv (zero_lt_one.trans_le ht),he'.symm.trans_le (slope_mono zero_lt_one ht)⟩
  have ht : -surplus x ≤ -surplus 1 := by
    apply increasing h₁ (fun s => -surplus s)
    intro t ht hu
    have hp := h.trans_le ht
    exact ⟨_,(first_deriv hp).neg,neg_nonneg.mpr ((slope_mono hp hu).trans_eq he')⟩
  linarith only [ht,he]

end
end Solution.Coupling.Ordered
