import Solution.Coupling.Alignment
import Solution.Coupling.Position

/-!
# Signed estimates for an entire family of rows
-/

namespace Solution.Coupling.Ordered
open stoch_to_det Finset Real
open Rounding (δ)
noncomputable section

variable {α : Type} [Fintype α] {q : α → ℝ} (r : α → α → ℝ)

def forward (a b c : α) := flag (r a c) (r b c)
def backward (a b c : α) := -flag (r b c) (r a c)

lemma rank_lower (hq : IsPMF q) (hr : ∀ a, IsPMF (r a)) :
    (∑ a, q a * total q (r a)) ≤
    2*(∑ a, q a*(rankCost q (r a) (forward r a) + rankCost q (r a) (backward r a))) := by
  have h := sum_le_sum (s := univ) fun c _ =>
    position hq (fun a => r a c) (fun a => (hr a).nonneg c) (hq.nonneg c)
  rw [sum_comm,← mul_sum,sum_comm (f := fun c a => q a*energy _ (r a c)*_)] at h
  simp only [below,above,mul_assoc,mul_add,sum_add_distrib,← mul_sum] at h
  simpa only [total,rankCost,forward,backward,mul_add,sum_add_distrib] using h

def signedRow (q : α → ℝ) (a : α) :=
  pairSum q (r a) (forward r a) + pairSum q (r a) (backward r a)

lemma signed_average (hq : IsPMF q) (hr : ∀ a, IsPMF (r a))
    (hs : ∀ a, q a ≠ 0 → AbsCont q (r a)) :
    (∑ a, q a * signedRow r q a) ≤ 3.902 * ∑ a, q a * ∑ c, δ (q c) (r a c) := by
  have h (a) : 49*(q a*(rankCost q (r a) (forward r a) + rankCost q (r a) (backward r a))) +
      500*(q a*signedRow r q a) ≤ 49/2*(q a*total q (r a)) +
      1951*(q a*∑ c, δ (q c) (r a c)) := by
    by_cases ha : q a = 0
    · simp [ha]
    have hf := align hq (hr a) (hs a ha) (s := forward r a)
      (fun b c => by unfold forward flag; split <;> norm_num)
    have hb := align hq (hr a) (hs a ha) (s := backward r a)
      (fun b c => by unfold backward flag; split <;> norm_num)
    unfold signedRow
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hf hb) (hq.nonneg a)]
  have ht := sum_le_sum (s := univ) fun a _ => h a
  simp only [sum_add_distrib,← mul_sum] at ht
  linarith only [ht,rank_lower r hq hr]

end
end Solution.Coupling.Ordered
