import Solution.Arms.Numbers

/-!
# Increasing the probability of a blank word

Conditional on the choice of arm, use the product with probability
0.91. Otherwise return zero. Hence a set of active coordinates with
product silence probability u is silent with probability blank u.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

def retain : ℝ := 91/100
def base : ℝ := 1444/10000
def blank (u : ℝ) := 1-retain+retain*u
def a : ℝ := 389298/1000000
def q : ℝ := 221404/1000000

lemma rate_pos : 0 < retain := by norm_num [retain]
lemma rate_le : retain ≤ 1 := by norm_num [retain]
lemma base_pos : 0 < base := by norm_num [base]
lemma positive : 0 < q := by norm_num [q]
lemma endpoint : 2*a + q = 1 := by norm_num [a,q]
lemma zero_price : blank base = q := by norm_num [blank,base,q,retain]
lemma blank_one : blank 1 = 1 := by rw [blank,mul_one,sub_add_cancel]
lemma blank_pos {x : ℝ} (h : 0 ≤ x) : 0 < blank x := by
  unfold blank retain
  linarith only [h]

end
end Solution.Arms
