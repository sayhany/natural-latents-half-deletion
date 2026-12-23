import Solution.Arms.Debit

/-!
# A rational majorant for the charge

The rational expression agrees with the loss up through order three
at zero. On the required interval its derivative dominates the exact
derivative.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

def major (y : ℝ) := y^2/16 + 3*y^3/64 / (1-0.805*y)

lemma major_deriv {y : ℝ} (hy : y ≤ 0.6) : HasDerivAt major
    (y/8 + 3*y^2*(3-2*0.805*y)/(64*(1-0.805*y)^2)) y := by
  have hp : 0 < 1-0.805*y := by linarith only [hy]
  have hd := (((hasDerivAt_id' y).pow 2).div_const 16).add
    (((((hasDerivAt_id' y).pow 3).const_mul 3).div_const 64).div
      (((hasDerivAt_id' y).const_mul 0.805).const_sub 1) hp.ne')
  convert hd using 1 <;> try rfl
  norm_num
  field_simp
  ring

lemma rational_loss {w : ℝ} (hw : 0 ≤ w) (h : w ≤ 0.6) : loss w ≤ major w := by
  have he : major 0 - loss 0 ≤ major w - loss w := by
    apply increasing hw (fun y => major y - loss y)
    intro y hy ht
    have hu := ht.trans h
    have h₁ : 0 < 1-y := by linarith only [hu]
    have h₂ : 0 < 8-y := by linarith only [hu]
    have h₃ : 0 < 1-0.805*y := by linarith only [hu]
    refine ⟨_,(major_deriv hu).sub (loss_deriv (by linarith only [hu])),?_⟩
    have hh := mul_nonneg (pow_nonneg hy 3)
      (show 0 ≤ 0.066875-0.110434375*y+0.005534375*y^2 by linarith only [hu,sq_nonneg y])
    have h₄ : 0 < 1-y*0.805 := by linarith only [hu]
    unfold lossSlope
    field_simp
    linarith only [hh]
  norm_num [major,loss] at he
  unfold loss major
  linarith only [he]

lemma cubic_loss {w W d : ℝ} (hw : 0 ≤ w) (h : w ≤ W) (hu : W ≤ 0.6) (hd : 0 ≤ d)
    (h₀ : 3/64 ≤ d*(1-0.805*W)) : loss w ≤ w^2/16+d*w^3 := by
  apply (rational_loss hw (h.trans hu)).trans
  apply add_le_add_right
  rw [div_le_iff₀ (by linarith : 0 < 1-0.805*w)]
  have ht : 3/64 ≤ d*(1-0.805*w) :=
    h₀.trans (mul_le_mul_of_nonneg_left (by linarith only [h]) hd)
  linarith only [mul_le_mul_of_nonneg_right ht (pow_nonneg hw 3)]

lemma log_quartic {u : ℝ} (hu : 0 ≤ u) (h : u < 1) :
    u + u^2/2 + u^3/3 + u^4/4 ≤ -log (1-u) := by
  have he : -log (1-0) - (0+0^2/2+0^3/3+0^4/4) ≤ -log (1-u) - (u+u^2/2+u^3/3+u^4/4) := by
    apply increasing hu (fun y => -log (1-y) - (y+y^2/2+y^3/3+y^4/4))
    intro y hy ht
    have hy' : 0 < 1-y := sub_pos.mpr (ht.trans_lt h)
    have hid := hasDerivAt_id' y
    have hd := (((hasDerivAt_log hy'.ne').comp y (hid.const_sub 1)).neg).sub
      (((hid.add ((hid.pow 2).div_const 2)).add ((hid.pow 3).div_const 3)).add ((hid.pow 4).div_const 4))
    refine ⟨_,hd,?_⟩
    norm_num
    field_simp
    linarith only [pow_nonneg hy 4]
  norm_num at he
  linarith only [he]

end
end Solution.Arms
