import Solution.Rounding.Product

/-!
# Inner products of product vectors

For a unit product U, the vectors obtained by varying one factor in
a direction perpendicular to that factor are pairwise orthogonal.
The part of a second unit product outside these directions and U
has norm at most the squared distance between the two products.
-/

namespace Solution.Spectrum
open stoch_to_det Finset Real Rounding
noncomputable section

variable {ι : Type} [Fintype ι]

def dot (a b : ι → ℝ) := ∑ i, a i * b i

lemma dot_symm (a b : ι → ℝ) : dot a b = dot b a :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma dot_sub (a b c : ι → ℝ) :
    dot (fun i => a i - b i) c = dot a c - dot b c := by
  simp [dot,sub_mul,sum_sub_distrib]

lemma dot_scale (a b : ι → ℝ) (r : ℝ) :
    dot (fun i => r * a i) b = r * dot a b := by
  simp [dot,mul_sum,mul_assoc]

lemma dot_nn (a : ι → ℝ) : 0 ≤ dot a a :=
  sum_nonneg fun i _ => mul_self_nonneg (a i)

lemma dot_sq (a b : ι → ℝ) : dot a b ^ 2 ≤ dot a a * dot b b :=
  by simpa only [dot,pow_two] using sum_mul_sq_le_sq_mul_sq univ a b

lemma square_sub (a b : ι → ℝ) (r : ℝ) :
    dot (fun i => a i - r * b i) (fun i => a i - r * b i) =
      dot a a - 2*r*dot a b + r^2*dot b b := by
  rw [dot_sub,dot_scale,dot_symm a,dot_sub,dot_scale,dot_symm b
    (fun i => a i - r * b i),dot_sub,dot_scale,dot_symm b a]
  ring

variable {n : ℕ} {α : Type} [Fintype α]
  {u v : Fin n → α → ℝ}

structure UnitRow (a : α → ℝ) : Prop where
  nn (x : α) : 0 ≤ a x
  unit : dot a a = 1

lemma overlap {a b : α → ℝ} (ha : UnitRow a) (hb : UnitRow b) :
    0 ≤ dot a b ∧ dot a b ≤ 1 := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (ha.nn i) (hb.nn i),?_⟩
  have h := dot_sq a b
  rw [ha.unit,hb.unit] at h
  nlinarith only [h]

lemma factor (u v : Fin n → α → ℝ) :
    dot (tensor u) (tensor v) = ∏ i, dot (u i) (v i) := by
  simpa only [dot,tensor,prod_mul_distrib] using
    (Fintype.prod_sum (fun i a => u i a * v i a)).symm

lemma tensor_unit (hu : ∀ i, UnitRow (u i)) : UnitRow (tensor u) :=
  ⟨fun x => prod_nonneg fun i _ => (hu i).nn _,by simp [factor,fun i => (hu i).unit]⟩

def turn (u : Fin n → α → ℝ) (i : Fin n) (b : α → ℝ) :=
  tensor (Function.update u i b)

lemma turn_dot (u v : Fin n → α → ℝ) (i : Fin n) (b : α → ℝ) :
    dot (turn u i b) (tensor v) =
      dot b (v i) * ∏ j ∈ univ.erase i, dot (u j) (v j) := by
  rw [turn,factor,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

def perp (u v : Fin n → α → ℝ) (i : Fin n) := fun x : α =>
  v i x - dot (u i) (v i) * u i x

def tangent (u v : Fin n → α → ℝ) (i : Fin n) :=
  turn u i (perp u v i)

lemma perp_dot (hu : ∀ i, UnitRow (u i)) (v : Fin n → α → ℝ) (i : Fin n) :
    dot (perp u v i) (u i) = 0 := by
  unfold perp
  rw [dot_sub,dot_scale,dot_symm (v i) _,(hu i).unit,mul_one,sub_self]

lemma tangent_dot (hu : ∀ i, UnitRow (u i)) (v : Fin n → α → ℝ) (i : Fin n) :
    dot (tangent u v i) (tensor u) = 0 := by
  rw [tangent,turn_dot,perp_dot hu,zero_mul]

lemma different (hu : ∀ i, UnitRow (u i)) (v : Fin n → α → ℝ)
    {i j : Fin n} (h : i ≠ j) :
    dot (tangent u v i) (tangent u v j) = 0 := by
  change dot (turn u i _) (tensor (Function.update u j _)) = 0
  rw [turn_dot,Function.update_of_ne h,perp_dot hu,zero_mul]

lemma same (hu : ∀ i, UnitRow (u i)) (hv : ∀ i, UnitRow (v i)) (i : Fin n) :
    dot (tangent u v i) (tangent u v i) = 1 - dot (u i) (v i)^2 := by
  have h : (∏ j ∈ univ.erase i, dot (u j) (Function.update u i (perp u v i) j)) = 1 :=
    prod_eq_one fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1,(hu j).unit]
  change dot (turn u i _) (tensor (Function.update u i _)) = _
  rw [turn_dot,h,Function.update_self,mul_one]
  unfold perp
  rw [square_sub,(hu i).unit,(hv i).unit,
    dot_symm (v i) (u i)]
  ring

def skip (s : Fin n → ℝ) (i : Fin n) := ∏ j ∈ univ.erase i, s j

lemma target (hv : ∀ i, UnitRow (v i)) (u : Fin n → α → ℝ) (i : Fin n) :
    dot (tangent u v i) (tensor v) =
      (1 - dot (u i) (v i)^2) * skip (fun j => dot (u j) (v j)) i := by
  rw [tangent,turn_dot]
  unfold perp
  rw [dot_sub,dot_scale,(hv i).unit,pow_two,skip]

end
end Solution.Spectrum
