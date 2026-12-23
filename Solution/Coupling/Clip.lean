import Solution.Coupling.Group
import Solution.Coupling.Comparison

/-!
# Clipping the second posterior transition

On edge (a,d), retain the transition probability up to a fixed
multiple of the representative's row. On acceptance reveal only
g(a), and on rejection reveal a.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Replicas
noncomputable section

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ} (V : NLatent p)
variable (g : Plan V)

abbrev Label := V.ι ⊕ V.ι

def gap (a : V.ι) := rejected g.cap (row V a) (row V (g a))

def accept (a d : V.ι) := min (row V a d) (g.cap * row V (g a) d) / row V a d

def coin (a d : V.ι) : Label V → ℝ
  | .inl j => if g a = j then accept V g a d else 0
  | .inr j => if a = j then 1 - accept V g a d else 0

def residual (a d : V.ι) := row V a d * (1 - accept V g a d)

lemma accept_range (a d : V.ι) : 0 ≤ accept V g a d ∧ accept V g a d ≤ 1 := by
  have ha := (row_pmf V a).nonneg d
  have hb := mul_nonneg (zero_le_one.trans g.large) ((row_pmf V (g a)).nonneg d)
  refine ⟨div_nonneg (le_min ha hb) ha,?_⟩
  rcases ha.eq_or_lt with h|h
  · simp [accept,← h]
  exact (div_le_iff₀ h).mpr (by simp)

lemma coin_pmf (a d : V.ι) : IsPMF (coin V g a d) := by
  have h := accept_range V g a d
  constructor
  · rintro (j|j) <;> rw [coin] <;> split <;> linarith
  rw [mass,Fintype.sum_sum_type]
  simp [coin]

lemma accepted_mass (a d : V.ι) :
    row V a d * accept V g a d = min (row V a d) (g.cap * row V (g a) d) := by
  by_cases h : row V a d = 0
  · simp [h,min_eq_left (mul_nonneg (zero_le_one.trans g.large) ((row_pmf V (g a)).nonneg d))]
  exact mul_div_cancel₀ _ h

lemma residual_nn (a d : V.ι) : 0 ≤ residual V g a d :=
  mul_nonneg ((row_pmf V a).nonneg _) (sub_nonneg.mpr (accept_range V g a d).2)

lemma residual_sum (a : V.ι) : ∑ d, residual V g a d = gap V g a := by
  simp only [gap,rejected,residual,mul_sub,mul_one,accepted_mass]

lemma gap_nn (a : V.ι) : 0 ≤ gap V g a :=
  (residual_sum V g a) ▸ sum_nonneg (fun i _ => residual_nn V g a i)

def fallback (a d : V.ι) :=
  if gap V g a = 0 then row V a d else residual V g a d / gap V g a

lemma fallback_pmf (a : V.ι) : IsPMF (fallback V g a) := by
  by_cases h : gap V g a = 0
  · simpa only [show fallback V g a = row V a by funext; simp [fallback,h]] using row_pmf V a
  constructor
  · intro d
    simp only [fallback,if_neg h]
    exact div_nonneg (residual_nn V g a d) (gap_nn V g a)
  simp only [mass,fallback,if_neg h,← sum_div,residual_sum,div_self h]

lemma fallback_mul (a d : V.ι) : gap V g a * fallback V g a d = residual V g a d := by
  rw [fallback]
  split
  · rename_i h
    rw [h,zero_mul]
    exact le_antisymm (residual_nn V g a d) ((single_le_sum (fun i _ => residual_nn V g a i)
      (mem_univ d)).trans_eq ((residual_sum V g a).trans h))
  exact mul_div_cancel₀ _ (by assumption)

def major : V.ι × Label V → ℝ
  | (a,.inl j) => if g a = j then V.prior a else 0
  | (a,.inr j) => if a = j then V.prior a * gap V g a else 0

def prediction : Label V → V.ι → ℝ
  | .inl j => row V j
  | .inr j => fallback V g j

lemma major_nn (z : V.ι × Label V) : 0 ≤ major V g z := by
  rcases z with ⟨a,j|j⟩
  · simp only [major]
    split
    · exact V.prior_isPMF.nonneg _
    exact le_rfl
  simp only [major]
  split
  · exact mul_nonneg (V.prior_isPMF.nonneg _) (gap_nn V g a)
  exact le_rfl

lemma predict_pmf (j : Label V) : IsPMF (prediction V g j) := by
  cases j with
  | inl i => exact row_pmf V i
  | inr i => exact fallback_pmf V g i

lemma coin_support (a d : V.ι) (c : Label V) (h : edge V a d * coin V g a d c ≠ 0) :
    0 < major V g (a,c) * prediction V g c d := by
  rcases c with j|j
  · by_cases he : g a = j
    · subst j
      rw [coin,if_pos rfl,edge,mul_assoc,accepted_mass] at h
      rw [major,prediction,if_pos rfl]
      apply (mul_nonneg (V.prior_isPMF.nonneg _) ((row_pmf V (g a)).nonneg d)).lt_of_ne
      intro hn
      rcases mul_eq_zero.mp hn.symm with e|e
      · exact h (by rw [e,zero_mul])
      exact h (by rw [e,mul_zero,min_eq_right ((row_pmf V a).nonneg d),mul_zero])
    simp [coin,he] at h
  by_cases he : a = j
  · subst j
    rw [coin,if_pos rfl,edge,mul_assoc] at h
    rw [major,if_pos rfl,prediction,mul_assoc,fallback_mul]
    exact (mul_nonneg (V.prior_isPMF.nonneg _) (residual_nn V g a d)).lt_of_ne (Ne.symm h)
  simp [coin,he] at h

end
end Solution.Coupling
