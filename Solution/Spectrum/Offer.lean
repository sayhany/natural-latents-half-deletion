import Solution.Spectrum.Cutoff

/-!
# One product and one reserved region

The mass t is available for a new product model. The remaining mass
is reserved for observations outside C. The two power inequalities
encode the logarithmic loss bounds on the two regions. The auxiliary
measure z has mass at most one, so its relative entropy is nonnegative.
-/

namespace Solution.Spectrum
open stoch_to_det Finset Real Rounding
noncomputable section

variable {n : ℕ} {α : Type} [Fintype α]
  {u v : Fin n → α → ℝ}
variable {F : Words n α → ℝ}

structure Offer [DecidableEq α] (F : Words n α → ℝ) where
  u : Fin n → α → ℝ
  unit : ∀ i, UnitRow (u i)
  t : ℝ
  lo : 0 ≤ t
  hi : t ≤ 1
  C : Finset (Words n α)
  z : Words n α → ℝ
  nn : ∀ x, 0 ≤ z x
  mass : ∑ x, z x ≤ 1
  main : ∀ x ∈ C, F x ^ 23 ≤ z x ^ 9 * (t * tensor u x)^5
  tail : ∀ x ∈ Cᶜ, 2^5 * F x ^ 18 ≤ z x ^ 9 * (1-t)^5

lemma capped_sum (hu : ∀ i, UnitRow (u i))
    {c L : ℝ} (he : c = dot (tensor u) F) :
    ∑ x, capped L (c * tensor u x) (F x) ≤
      c^2 + factorPrice L * dot (errorVec F u) (errorVec F u) := by
  have ht : ∑ x, (c * tensor u x)^2 = c^2 := by
    simp only [mul_pow,← mul_sum]
    rw [show (∑ x, tensor u x ^ 2) = 1 by simpa only [dot,pow_two] using (tensor_unit hu).unit,
      mul_one]
  have hd : ∑ x, 23/9*(c*tensor u x)*(F x - c*tensor u x) = 0 := by
    calc
      _ = 23/9*c * dot (tensor u) (errorVec F u) := by
        rw [dot,mul_sum]
        exact sum_congr rfl fun x _ => by unfold errorVec; rw [← he]; ring
      _ = 0 := by rw [error_perp hu,mul_zero]
  unfold capped
  rw [sum_add_distrib,sum_add_distrib,ht,hd,add_zero,← mul_sum]
  rw [he]
  simp only [dot,errorVec,pow_two,le_refl]

variable [DecidableEq α]

lemma near_offer (hu : ∀ i, UnitRow (u i)) (hf : ∀ x, 0 ≤ F x)
    {c : ℝ} (he : c = dot (tensor u) F) (hc : 3/4 ≤ c) (hc' : c < 1)
    (hd : dot (errorVec F u) (errorVec F u) ≤ 2*(1-c)^2*(1-(1-c)/3)) :
    Nonempty (Offer F) := by
  obtain ⟨L,hL,h₁,h₂⟩ := choose_cap (sub_pos.mpr hc') (by linarith)
  have hc₀ : 0 ≤ c := by linarith
  let C := univ.filter fun x => F x ≤ L*(c*tensor u x)
  refine ⟨⟨u,hu,c,hc₀,hc'.le,C,fun x => capped L (c*tensor u x) (F x),?_,?_,?_,?_⟩⟩
  · intro x
    exact (cap_basic hL).1.trans (cap_basic hL).2
  · apply (capped_sum hu he).trans
    rw [sub_sub_cancel] at h₂
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hd
      (show 0 ≤ factorPrice L by linarith only [price_lower hL])) _).trans h₂
  · exact fun x hx => cap_below hL (mul_nonneg hc₀ ((tensor_unit hu).nn x)) (hf x)
      (mem_filter.mp hx).2
  intro x hx
  have h : ¬ F x ≤ L*(c*tensor u x) := fun hh =>
    mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have h₃ := cap_above hL (mul_nonneg hc₀ ((tensor_unit hu).nn x)) (le_of_not_ge h)
  have ht := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (1-c)^5)
  rw [mul_right_comm,← mul_pow,h₁] at ht
  exact ht

lemma far_offer (hu : ∀ i, UnitRow (u i)) (hb : dot F F ≤ 0.68) :
    Nonempty (Offer F) := by
  refine ⟨⟨u,hu,0,le_rfl,zero_le_one,∅,fun x => 1.47 * (F x)^2,
    fun x => by positivity,?_,by simp,?_⟩⟩
  · rw [← mul_sum]
    simp only [pow_two]
    exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1.47)).trans (by norm_num)
  intro x _
  linarith only [show 0 ≤ F x ^ 18 by positivity]

lemma exact_offer (hu : ∀ i, UnitRow (u i)) (he : dot (tensor u) F = 1)
    (hd : dot (errorVec F u) (errorVec F u) ≤ 0) :
    Nonempty (Offer F) := by
  refine ⟨⟨u,hu,1,zero_le_one,le_rfl,univ,fun x => (tensor u x)^2,fun _ => sq_nonneg _,
    ?_,?_,by simp⟩⟩
  · simpa only [pow_two,dot] using (tensor_unit hu).unit.le
  intro x _
  have hx := (single_le_sum (f := fun y => errorVec F u y * errorVec F u y)
    (fun y _ => mul_self_nonneg _) (mem_univ x)).trans hd
  simp only [errorVec,he,one_mul] at hx
  have hh : F x = tensor u x := by nlinarith
  rw [hh]
  exact le_of_eq (by ring)

theorem offer {β : Type} [Fintype β] {w : β → ℝ} {r : β → Fin n → α → ℝ}
    (hw : IsPMF w) (hr : ∀ j i, UnitRow (r j i)) (hf : F = blend w r) :
    Nonempty (Offer F) := by
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := approximate hw hr hf
  rcases h₂.eq_or_lt with h|h
  · rw [h] at h₃
    exact exact_offer hu h (by simpa using h₃)
  rcases le_total (3/4) (dot (tensor u) F) with he|he
  · exact near_offer hu (hf.symm ▸ blend_nn hw hr) rfl he h h₃
  apply far_offer hu
  rw [error_sq hu] at h₃
  let c := dot (tensor u) F
  rcases le_total c 0.68 with ht|ht
  · exact h₁.trans ht
  change c ≤ 3/4 at he
  have hh : 0 ≤ (3/4-c)*(2*c^2+9/2*c-21/8) := by
    apply mul_nonneg (sub_nonneg.mpr he)
    linarith only [sq_nonneg c,ht]
  unfold c at hh
  linarith only [h₃,hh]

end
end Solution.Spectrum
