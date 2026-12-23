import Solution.Baseline
import Solution.Arms.Witness
import Solution.Certificate.Two
import Solution.Certificate.Three
import Solution.Certificate.Four
import Solution.Moments.Estimate

/-!
# Half-deletion natural latents

The survivor estimate and posterior grouping apply to every positive
deletion budget up to the word length. At half deletion, refining the
stochastic labels before fixing the race gives an absolute constant.
The uniform lower witness adds a shared all-zero atom to a mixture
of two products on disjoint blocks, using binary letters throughout.
-/

namespace Solution
open A3Challenge

theorem uniform_upper (j : ℕ) : UpperAt j 67.605 := by
  intro k p hp
  let : Nonempty (stoch_to_det.DeletionSet (j + 2) ((j + 2) / 2)) := deletionHalf j
  exact Coupling.half_upper hp (by omega)

theorem upper_growth : A3Challenge.UpperGrowth := by
  intro j
  have h := uniform_upper j
  norm_num at h ⊢
  exact h

theorem resolution : A3Challenge.Resolution := ⟨67.605, uniform_upper⟩

theorem lower_2 : A3Challenge.Lower_2 := by
  let : Nonempty (stoch_to_det.DeletionSet 2 1) := deletionHalf 0
  exact ⟨1, Certificate.Two.data.law, Certificate.Two.law.probability, Certificate.Two.lower⟩

theorem lower_3 : A3Challenge.Lower_3 := by
  let : Nonempty (stoch_to_det.DeletionSet 3 1) := deletionHalf 1
  exact ⟨1, Certificate.Three.data.law, Certificate.Three.law.probability, Certificate.Three.lower⟩

theorem lower_4 : A3Challenge.Lower_4 := by
  let : Nonempty (stoch_to_det.DeletionSet 4 2) := deletionHalf 2
  exact ⟨1, Certificate.Four.data.law, Certificate.Four.law.probability, Certificate.Four.lower⟩

theorem growth : A3Challenge.Growth := by
  intro j
  norm_num
  match j with
  | 0 => exact Arms.weaken lower_2 (by norm_num)
  | 1 => exact Arms.weaken lower_3 (by norm_num)
  | j+2 => exact Arms.lower_large (j+2) (by unfold half; omega)

end Solution
