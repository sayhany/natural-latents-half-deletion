import Solution.Arms.Discount

/-!
# Interpolating the charge in the retained mass

The loss is convex and increasing on [0,1). Its perspective is convex
too, so the charge at zero and one other endpoint gives a lower bound
throughout the interval.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

def lossSlope (w : ℝ) := w / ((1-w)*(8-w))

lemma loss_deriv {w : ℝ} (h : w < 1) : HasDerivAt loss (lossSlope w) w := by
  have h₁ : 0 < 1-w/8 := by linarith
  have h₂ : 0 < 1-w := by linarith
  have h₃ : 0 < 8-w := by linarith
  have hd := ((((hasDerivAt_log h₁.ne').comp w (((hasDerivAt_id' w).div_const 8).const_sub 1)).const_mul 8).sub
    ((hasDerivAt_log h₂.ne').comp w ((hasDerivAt_id' w).const_sub 1))).div_const 7
  convert hd using 1 <;> try rfl
  unfold lossSlope
  field_simp
  ring

lemma loss_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1) :
    lossSlope x ≤ lossSlope y := by
  unfold lossSlope
  apply div_le_div₀ (hx.trans h) h
    (mul_pos (sub_pos.mpr hy) (by linarith)) _
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

lemma loss_tangent {x y : ℝ} (hx : 0 ≤ x) (h₁ : x < 1) (hy : 0 ≤ y) (h₂ : y < 1) :
    loss x + lossSlope x * (y-x) ≤ loss y := by
  rcases le_total x y with h|h
  · have he : loss x - lossSlope x*x ≤ loss y - lossSlope x*y := by
      apply increasing h (fun z => loss z - lossSlope x*z)
      intro z hz ht
      refine ⟨_,(loss_deriv (ht.trans_lt h₂)).sub ((hasDerivAt_id' z).const_mul _),?_⟩
      rw [mul_one,sub_nonneg]
      exact loss_mono hx hz (ht.trans_lt h₂)
    linarith only [he]
  have he : lossSlope x*y - loss y ≤ lossSlope x*x - loss x := by
    apply increasing h (fun z => lossSlope x*z - loss z)
    intro z hz ht
    refine ⟨_,((hasDerivAt_id' z).const_mul _).sub (loss_deriv (ht.trans_lt h₁)),?_⟩
    rw [mul_one,sub_nonneg]
    exact loss_mono (hy.trans hz) ht h₁
  linarith only [he]

lemma debit_tangent {u x y : ℝ} (hu : 0 ≤ u) (hx : 0.455*u < a-x)
    (hy : 0.455*u < a-y) :
    let w := 0.455*u/(a-x)
    (a-y)*loss w + lossSlope w * (0.455*u-(a-y)*w) ≤ debit u y := by
  let w := 0.455*u/(a-x)
  have hn : 0 ≤ 0.455*u := by positivity
  have h₁ := hn.trans_lt hx
  have h₂ := hn.trans_lt hy
  have h := loss_tangent (div_nonneg hn h₁.le) ((div_lt_one h₁).mpr hx)
    (div_nonneg hn h₂.le) ((div_lt_one h₂).mpr hy)
  have ht := mul_le_mul_of_nonneg_left h h₂.le
  change (a-y)*(loss w + lossSlope w * (0.455*u/(a-y)-w)) ≤ debit u y at ht
  rw [mul_add,mul_left_comm (a-y) (lossSlope w),mul_sub,mul_div_cancel₀ _ h₂.ne'] at ht
  exact ht

lemma reserve_line {m : ℕ} {u x y k d : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x)
    (hy : x ≤ y) (hp : 0 < y) (hc : 0.455*u < a-y)
    (h₁ : k ≤ reserve m u 0) (h₂ : k-d*y ≤ reserve m u y) :
    k-d*x ≤ reserve m u x := by
  have ht : 0.455*u < a-x := by linarith
  have hr : y*debit u x ≤ (y-x)*debit u 0 + x*debit u y := by
    have h₀ := mul_le_mul_of_nonneg_left (debit_tangent hu ht (show 0.455*u < a-0 by linarith)) (sub_nonneg.mpr hy)
    have h₁' := mul_le_mul_of_nonneg_left (debit_tangent hu ht hc) hx
    let w := 0.455*u/(a-x)
    have he : (a-x)*w = 0.455*u := mul_div_cancel₀ _ (by linarith)
    have hev := congrArg (fun a => y * lossSlope w * a) he
    unfold w at hev
    unfold debit at *
    linarith only [h₀,h₁',hev]
  unfold reserve at h₁ h₂ ⊢
  rw [le_div_iff₀ (log_pos one_lt_two)] at h₁ h₂ ⊢
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hy),mul_le_mul_of_nonneg_left h₂ hx,
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) m)]

end
end Solution.Arms
