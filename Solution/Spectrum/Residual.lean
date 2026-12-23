import Solution.Spectrum.Geometry

/-!
# A second order estimate for products

Bound the squared norm of the residual by the probability of at
least two failures in a product experiment. The scalar estimate
uses an induction on the coordinates.
-/

namespace Solution.Spectrum
open stoch_to_det Finset Real Rounding
noncomputable section

variable {n : ℕ} {α : Type} [Fintype α]
  {u v : Fin n → α → ℝ}

lemma failures (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (S : Finset (Fin n)) :
    1 - (∏ i ∈ S, s i)^2 - ∑ i ∈ S, (1 - s i ^ 2) * (∏ j ∈ S.erase i, s j)^2 ≤
      2 * (1 - ∏ i ∈ S, s i)^2 * (1 - (1 - ∏ i ∈ S, s i)/3) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h (j : Fin n) (hj : j ∈ S) :
        (1 - s j ^ 2) * (∏ k ∈ (insert i S).erase j, s k)^2 =
          s i ^ 2 * ((1 - s j ^ 2) * (∏ k ∈ S.erase j, s k)^2) := by
      rw [erase_insert_of_ne (show i ≠ j from by rintro rfl; contradiction),
        prod_insert (by simp [hi])]
      ring
    rw [sum_insert hi,sum_congr rfl h,← mul_sum,erase_insert hi,prod_insert hi]
    let a := ∏ j ∈ S, s j
    have ha : 0 ≤ a := prod_nonneg fun j _ => (hs j).1
    have ha' : 0 ≤ 1-a := sub_nonneg.mpr (prod_le_one (fun j _ => (hs j).1)
      (fun j _ => (hs j).2))
    obtain ⟨hz,hl⟩ := hs i
    have hm := sub_nonneg.mpr hl
    have hd : 0 ≤ (1-s i)*((1-s i)*(3*a^2+1) + 2*s i*(1-a)^3 + 2*s i*(1-s i)*a^3) := by
      positivity
    unfold a at hd
    linarith only [mul_le_mul_of_nonneg_left ih (sq_nonneg (s i)),hd]

def coef (u v : Fin n → α → ℝ) := skip (fun j => dot (u j) (v j))

def residual (u v : Fin n → α → ℝ) (S : Finset (Fin n)) := fun x =>
  tensor v x - dot (tensor u) (tensor v) * tensor u x -
    ∑ i ∈ S, coef u v i * tangent u v i x

lemma residual_dot (u v : Fin n → α → ℝ) (S : Finset (Fin n)) (a : Words n α → ℝ) :
    dot (residual u v S) a = dot (tensor v) a - dot (tensor u) (tensor v) * dot (tensor u) a -
      ∑ i ∈ S, coef u v i * dot (tangent u v i) a := by
  unfold residual
  rw [dot_sub,dot_sub,dot_scale]
  congr 1
  simp only [dot,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

lemma residual_norm (hu : ∀ i, UnitRow (u i)) (hv : ∀ i, UnitRow (v i))
    (S : Finset (Fin n)) :
    dot (residual u v S) (residual u v S) =
      1 - dot (tensor u) (tensor v)^2 - ∑ i ∈ S, (1 - dot (u i) (v i)^2) * coef u v i^2 := by
  induction S using Finset.induction_on with
  | empty =>
    unfold residual
    simp only [sum_empty,sub_zero]
    rw [square_sub,(tensor_unit hu).unit,(tensor_unit hv).unit,dot_symm (tensor v)]
    ring
  | @insert i S hi ih =>
    have he : residual u v (insert i S) =
        fun x => residual u v S x - coef u v i * tangent u v i x := by
      ext x
      rw [residual,residual,sum_insert hi]
      ring
    have hx : dot (residual u v S) (tangent u v i) =
        (1 - dot (u i) (v i)^2) * coef u v i := by
      rw [residual_dot,dot_symm (tensor u) (tangent u v i),tangent_dot hu,
        dot_symm (tensor v) _,target hv]
      rw [sum_eq_zero (fun j hj => by rw [different hu v
        (show j ≠ i from by rintro rfl; contradiction),mul_zero]),mul_zero,sub_zero,sub_zero]
      rfl
    rw [he,square_sub,ih,hx,same hu hv,sum_insert hi]
    ring

lemma residual_bound (hu : ∀ i, UnitRow (u i)) (hv : ∀ i, UnitRow (v i)) :
    dot (residual u v univ) (residual u v univ) ≤
      2 * (1 - dot (tensor u) (tensor v))^2 * (1 - (1 - dot (tensor u) (tensor v))/3) := by
  rw [residual_norm hu hv,factor]
  exact failures _ (fun i => overlap (hu i) (hv i)) univ

end
end Solution.Spectrum
