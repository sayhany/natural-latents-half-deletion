import Solution.Spectrum.Residual
import Mathlib.Topology.Order.Compact

/-!
# A best nonnegative unit product

Maximize overlap on a compact set. Fixing all rows but one gives
a nonnegative linear functional in the remaining row. A maximizing
row is parallel to this functional whenever the functional is nonzero.
-/

namespace Solution.Spectrum
open stoch_to_det Finset Real Rounding
noncomputable section

variable {n : ℕ} {α : Type} [Fintype α]
  {u v : Fin n → α → ℝ}

def Best (F : Words n α → ℝ) (u : Fin n → α → ℝ) :=
  ∀ v : Fin n → α → ℝ, (∀ i, UnitRow (v i)) → dot (tensor v) F ≤ dot (tensor u) F

lemma UnitRow.le {a : α → ℝ} (ha : UnitRow a) (x : α) : a x ≤ 1 := by
  have h : a x * a x ≤ dot a a := single_le_sum (fun y _ => mul_self_nonneg (a y))
    (mem_univ x)
  rw [ha.unit] at h
  nlinarith

lemma exists_best (F : Words n α → ℝ) (hv : ∀ i, UnitRow (v i)) :
    ∃ u, (∀ i, UnitRow (u i)) ∧ Best F u := by
  let I : Set (Fin n → α → ℝ) := Set.Icc 0 1
  let S := {u : Fin n → α → ℝ | ∀ i, dot (u i) (u i) = 1}
  have hc : IsClosed S := by
    unfold S
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_eq _ continuous_const
    unfold dot
    fun_prop
  have hm : IsCompact (I ∩ S) := isCompact_Icc.inter_right hc
  have hi {a : Fin n → α → ℝ} (h : ∀ i, UnitRow (a i)) : a ∈ I ∩ S :=
    ⟨⟨fun i => (h i).nn,fun i => (h i).le⟩,fun i => (h i).unit⟩
  have ht : Continuous (fun u : Fin n → α → ℝ => dot (tensor u) F) := by
    unfold dot tensor
    fun_prop
  obtain ⟨u,hu,h⟩ := hm.exists_isMaxOn ⟨v,hi hv⟩ ht.continuousOn
  exact ⟨u,fun i => ⟨hu.1.1 i,hu.2 i⟩,fun _ ha => h (hi ha)⟩

lemma linear_max {a f b : α → ℝ} (ha : UnitRow a) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ w, UnitRow w → dot f w ≤ dot f a) (hb : dot b a = 0) :
    dot f b = 0 := by
  have ht : dot f f ≤ dot f a ^ 2 := by
    rcases (dot_nn f).eq_or_lt with he|he
    · rw [← he]; exact sq_nonneg _
    let t := √(dot f f)
    have ht : 0 < t := sqrt_pos.mpr he
    have heq : t^2 = dot f f := sq_sqrt he.le
    have hu : UnitRow (fun x => t⁻¹ * f x) := by
      refine ⟨fun x => mul_nonneg (inv_nonneg.mpr ht.le) (hf x),?_⟩
      rw [dot_scale,dot_symm f,dot_scale,← heq]
      field_simp
    have hs := h _ hu
    rw [dot_symm f,dot_scale,← heq,pow_two,inv_mul_cancel_left₀ ht.ne' t] at hs
    exact heq.symm.le.trans (pow_le_pow_left₀ ht.le hs 2)
  have hs := dot_sq (fun x => f x - dot f a * a x) b
  rw [square_sub,ha.unit,dot_sub,dot_scale,dot_symm a b,hb,mul_zero,sub_zero] at hs
  have hz : dot f b ^ 2 ≤ 0 := hs.trans (mul_nonpos_of_nonpos_of_nonneg
    (by linarith only [ht]) (dot_nn b))
  nlinarith only [hz]

variable [DecidableEq α] {F : Words n α → ℝ}

def contraction (F : Words n α → ℝ) (u : Fin n → α → ℝ) (i : Fin n) :=
  push (coordinateView i) (fun x => F x * ∏ j ∈ univ.erase i, u j (x j))

lemma contraction_eq (F : Words n α → ℝ) (u : Fin n → α → ℝ) (i : Fin n) (b : α → ℝ) :
    dot (contraction F u i) b = dot (turn u i b) F := by
  rw [contraction,dot,sum_push_mul,dot]
  apply sum_congr rfl
  intro x _
  change F x * _ * b (x i) = _ * F x
  rw [turn,tensor,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  rw [prod_congr (s₁ := univ.erase i) (s₂ := univ.erase i)
    (f := fun j => Function.update u i b j (x j)) (g := fun j => u j (x j)) rfl
    (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])]
  ring

lemma perpendicular (hu : ∀ i, UnitRow (u i)) (hf : ∀ x, 0 ≤ F x) (h : Best F u)
    (v : Fin n → α → ℝ) (i : Fin n) : dot (tangent u v i) F = 0 := by
  unfold tangent
  rw [← contraction_eq]
  apply linear_max (hu i) _ _ (perp_dot hu v i)
  · exact fun _ => sum_nonneg fun x _ =>
      mul_nonneg (hf x) (prod_nonneg fun j _ => (hu j).nn _)
  intro w hw
  rw [contraction_eq,contraction_eq,turn,turn,Function.update_eq_self]
  apply h
  intro j
  by_cases hj : j = i
  · rwa [hj,Function.update_self]
  rw [Function.update_of_ne hj]
  exact hu j

end
end Solution.Spectrum
