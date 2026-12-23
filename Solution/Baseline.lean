import Challenge.A3
import Solution.Coupling.Price

/-!
# Specializations of the upper bound at small sizes

These use the direct charge for the same posterior grouping as in
the uniform bound.
-/

namespace Solution
open A3Challenge Coupling

lemma upper_fixed {j : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : (half j : ℝ) + ((j+2:ℕ):ℝ) * price (j+2) ≤ half j * c) : UpperAt j c := by
  intro k p hp
  exact Coupling.upper hp (m := half j) (by unfold half; omega) (by unfold half; omega) hc h

theorem upper_2 : A3Challenge.Upper_2 := by
  apply upper_fixed <;> norm_num [half,price,directPrice,weight,fee,min_def,max_def]

theorem upper_3 : A3Challenge.Upper_3 := by
  apply upper_fixed <;> norm_num [half,price,directPrice,weight,fee,min_def,max_def]

theorem upper_4 : A3Challenge.Upper_4 := by
  apply upper_fixed <;> norm_num [half,price,directPrice,weight,fee,min_def,max_def]

end Solution
