import Solution.Certificate.Entropy

/-!
# Integer certificates for cell entropies

Given a table bounding information content, count the mass in each
observation fiber using natural numbers. No operation on real numbers
is required in the finite subset checks.
-/

namespace Solution.Certificate
open stoch_to_det Finset
noncomputable section

variable {n : ℕ} {γ : Type} [DecidableEq γ]

def total : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m+1, a => a 0 + total m (fun i => a i.succ)

lemma total_eq (a : Fin n → ℕ) : total n a = ∑ i, a i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Fin.sum_univ_succ]

def count (w : Fin n → ℕ) (s : Fin n → Bool) (f : Fin n → γ) (i : Fin n) :=
  total n (fun j => if s j ∧ f j = f i then w j else 0)

def charge (w : Fin n → ℕ) (s : Fin n → Bool) (f : Fin n → γ) (a : ℕ → ℕ) :=
  total n (fun i => if s i then w i * a (count w s f i) else 0)

def prob (w : Fin n → ℕ) (d : ℕ) (i : Fin n) : ℝ := (w i : ℝ) / d

lemma prob_pmf {w : Fin n → ℕ} {d : ℕ} (hd : 0 < d) (hw : total n w = d) :
    IsPMF (prob w d) := by
  refine ⟨fun i => by unfold prob; positivity,?_⟩
  rw [total_eq] at hw
  simp only [mass,prob,← sum_div,← Nat.cast_sum,hw,div_self (by positivity : (d:ℝ) ≠ 0)]

lemma count_le {w : Fin n → ℕ} {d : ℕ} (hw : total n w = d) (s : Fin n → Bool)
    (f : Fin n → γ) (i : Fin n) : count w s f i ≤ d := by
  rw [← hw,count,total_eq,total_eq]
  apply sum_le_sum
  intro j _
  split <;> simp

lemma charge_cast (w : Fin n → ℕ) (s : Fin n → Bool) (f : Fin n → γ) (a : ℕ → ℕ) :
    (charge w s f a : ℝ) =
      ∑ i, if s i then (w i : ℝ) * a (count w s f i) else 0 := by
  simp [charge,total_eq]

lemma cell_scaled {d : ℕ} (hd : 0 < d) (scale : ℕ) (w : Fin n → ℕ) (s : Fin n → Bool)
    (f : Fin n → γ) :
    (d:ℝ)*scale * cell (prob w d) s f =
      ∑ i, if s i then (w i : ℝ) * (scale * (-lg ((count w s f i : ℝ)/d))) else 0 := by
  rw [cell,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : s i
  · have he : (∑ j, if s j ∧ f j = f i then prob w d j else 0) =
        (count w s f i : ℝ)/d := by
      simp only [count,total_eq,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,sum_div,ite_div,
        zero_div,prob]
    rw [if_pos h, if_pos h, he, prob]
    field_simp
  · simp [h]

theorem estimate {w : Fin n → ℕ} {d scale : ℕ} {lo hi : ℕ → ℕ}
    (hd : 0 < d) (hw : total n w = d)
    (hlg : ∀ i : ℕ, i ≤ d → (lo i : ℝ) ≤ scale * (-lg ((i:ℝ)/d)) ∧
      (scale:ℝ) * (-lg ((i:ℝ)/d)) ≤ hi i)
    (s : Fin n → Bool) (f : Fin n → γ) :
    (charge w s f lo : ℝ) ≤ (d:ℝ)*scale * cell (prob w d) s f ∧
    (d:ℝ)*scale * cell (prob w d) s f ≤ charge w s f hi := by
  rw [cell_scaled hd,charge_cast,charge_cast]
  constructor <;> apply sum_le_sum <;> intro i _ <;> by_cases h : s i <;> simp only [h,if_true,
    Bool.false_eq_true,if_false,le_refl]
  · exact mul_le_mul_of_nonneg_left (hlg _ (count_le hw s f i)).1 (by positivity)
  · exact mul_le_mul_of_nonneg_left (hlg _ (count_le hw s f i)).2 (by positivity)

end
end Solution.Certificate
