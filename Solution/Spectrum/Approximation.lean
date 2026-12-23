import Solution.Spectrum.Maximum

/-!
# The product approximation

If F is a convex combination of nonnegative unit products, choose
a unit product U with maximum overlap c. The error F - cU has norm
at most (1 - c) times the square root of 2(2 + c)/3. Orthogonality to every single row
variation is essential for this estimate.
-/

namespace Solution.Spectrum
open stoch_to_det Finset Real Rounding
noncomputable section

variable {n : ℕ} {α : Type} [Fintype α]
  {u v : Fin n → α → ℝ}

variable {β : Type} [Fintype β] {F : Words n α → ℝ}

def errorVec (F : Words n α → ℝ) (u : Fin n → α → ℝ) :=
  fun x => F x - dot (tensor u) F * tensor u x

lemma error_perp (hu : ∀ i, UnitRow (u i)) (F : Words n α → ℝ) :
    dot (tensor u) (errorVec F u) = 0 := by
  unfold errorVec
  rw [dot_symm,dot_sub,dot_scale,(tensor_unit hu).unit,dot_symm F,mul_one,sub_self]

lemma error_sq (hu : ∀ i, UnitRow (u i)) (F : Words n α → ℝ) :
    dot (errorVec F u) (errorVec F u) = dot F F - dot (tensor u) F ^ 2 := by
  unfold errorVec
  rw [square_sub,dot_symm F (tensor u),(tensor_unit hu).unit]
  ring

def blend (w : β → ℝ) (r : β → Fin n → α → ℝ) :=
  fun x => ∑ j, w j * tensor (r j) x

lemma blend_dot (w : β → ℝ) (r : β → Fin n → α → ℝ) (f : Words n α → ℝ) :
    dot (blend w r) f = ∑ j, w j * dot (tensor (r j)) f := by
  simp only [dot,blend,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

variable [DecidableEq α]

lemma weighted_error {x h d t : ℝ} (hh : 0 ≤ h) (hl : h ≤ 1) (ht : 0 ≤ t)
    (hx : x^2 ≤ 2*h^2*(1-h/3)*t) :
    2*d*x ≤ (t+2*d^2*(1-2*d/3))*h + 2*d^4/3 := by
  have ha : 2*d*x ≤ h*(t+2*d^2*(1-h/3)) := by
    have hn : 0 ≤ 1-h/3 := by linarith only [hl]
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg d),
      sq_nonneg (h*(t-2*d^2*(1-h/3)))]
  linarith only [ha,sq_nonneg (d*(h-d))]

lemma one_product (hu : ∀ i, UnitRow (u i)) (hf : ∀ x, 0 ≤ F x) (h : Best F u)
    (hv : ∀ i, UnitRow (v i)) (d : ℝ) :
    2*d*dot (tensor v) (errorVec F u) ≤
    (dot (errorVec F u) (errorVec F u)+2*d^2*(1-2*d/3))*(1-dot (tensor v) (tensor u)) +
      2*d^4/3 := by
  let e := errorVec F u
  have ht (i : Fin n) : dot (tangent u v i) e = 0 := by
    unfold e errorVec
    rw [dot_symm,dot_sub,dot_scale,dot_symm F,perpendicular hu hf h,dot_symm (tensor u) (tangent u v i),
      tangent_dot hu,mul_zero,sub_zero]
  have he : dot (residual u v univ) e = dot (tensor v) e := by
    rw [residual_dot,error_perp hu]
    simp only [ht,mul_zero,sum_const_zero,sub_zero]
  have hh := (dot_sq (residual u v univ) e).trans
    (mul_le_mul_of_nonneg_right (residual_bound hu hv) (dot_nn e))
  rw [he,dot_symm (tensor u)] at hh
  have h₁ := overlap (tensor_unit hv) (tensor_unit hu)
  exact weighted_error (sub_nonneg.mpr h₁.2) (sub_le_self _ h₁.1) (dot_nn e) hh

variable {w : β → ℝ} {r : β → Fin n → α → ℝ}

omit [DecidableEq α] in
lemma blend_nn (hw : IsPMF w) (hr : ∀ j i, UnitRow (r j i)) (x : Words n α) :
    0 ≤ blend w r x :=
  sum_nonneg fun j _ => mul_nonneg (hw.nonneg j) ((tensor_unit (hr j)).nn x)

theorem approximate (hw : IsPMF w) (hr : ∀ j i, UnitRow (r j i)) (hf : F = blend w r) :
    ∃ u : Fin n → α → ℝ, (∀ i, UnitRow (u i)) ∧
      dot F F ≤ dot (tensor u) F ∧ dot (tensor u) F ≤ 1 ∧
      dot (errorVec F u) (errorVec F u) ≤ 2 * (1 - dot (tensor u) F)^2 * (1 - (1-dot (tensor u) F)/3) := by
  have hn : Nonempty β := by
    by_contra! h
    have he := one hw
    simp at he
  obtain ⟨j⟩ := hn
  obtain ⟨u,hu,h⟩ := exists_best F (hr j)
  let c := dot (tensor u) F
  have mean (a : Words n α → ℝ) {z : ℝ} (hz : ∀ j, dot (tensor (r j)) a ≤ z) :
      dot F a ≤ z := by
    rw [hf,blend_dot]
    apply (sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (hz j) (hw.nonneg j)).trans
    rw [← sum_mul,one hw,one_mul]
  have hc : c ≤ 1 := by
    unfold c
    rw [dot_symm]
    exact mean _ fun j => (overlap (tensor_unit (hr j)) (tensor_unit hu)).2
  refine ⟨u,hu,mean F (fun j => h _ (hr j)),hc,?_⟩
  let e := errorVec F u
  have hp : ∀ x, 0 ≤ F x := hf.symm ▸ blend_nn hw hr
  have he : dot e e = ∑ j, w j * dot (tensor (r j)) e := by
    calc
      dot e e = dot F e := by
        change dot (fun x => F x - c * tensor u x) e = _
        rw [dot_sub,dot_scale,error_perp hu,mul_zero,sub_zero]
      _ = _ := by rw [hf,blend_dot]
  let d := 1-c
  have hh : 2*d*dot e e ≤ (dot e e+2*d^2*(1-2*d/3))*d + 2*d^4/3 := by
    have hit := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (one_product hu hp h (hr j) d) (hw.nonneg j)
    have ht : (∑ j, w j * dot (tensor (r j)) (tensor u)) = c := by
      rw [← blend_dot,← hf,dot_symm]
    simp only [mul_left_comm (w _) (2*d),mul_add,mul_sub,mul_one,sum_add_distrib,
      sum_sub_distrib,← sum_mul,← mul_sum (a := (2*d)),one hw,one_mul] at hit
    simp only [mul_left_comm (w _) (_+_),← mul_sum,ht] at hit
    unfold d e at *
    rw [← he] at hit
    linarith only [hit]
  change dot e e ≤ 2 * d^2 * (1-d/3)
  rcases hc.eq_or_lt with h₀|h₀
  · rw [show d = 0 by unfold d; linarith]
    have ht := error_sq hu F
    change dot e e = dot F F - c ^ 2 at ht
    have hf' : dot F F ≤ c := mean F fun j => h _ (hr j)
    rw [h₀] at ht hf'
    linarith only [ht,hf']
  apply le_of_mul_le_mul_left _ (show 0 < d from sub_pos.mpr h₀)
  linarith only [hh]

end
end Solution.Spectrum
