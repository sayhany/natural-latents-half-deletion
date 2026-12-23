import Solution.Arms.Discount
import Solution.Arms.Marginal

/-!
# Endpoint bounds for logarithms in the discounted product
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

lemma tariff_bounds : 0.13353 ≤ tariff ∧ tariff ≤ 0.133532 := by
  have he : -0.133532 ≤ log (875000/1000000) ∧ log (875000/1000000) ≤ -0.13353 := by
    have h := term_bounds 875000 1000000 16856431 16856458 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    have hl := log_from_term h.1 h.2
    norm_num at hl ⊢
    constructor <;> linarith only [hl.1,hl.2,log_two_gt_d9,log_two_lt_d9]
  norm_num [tariff] at he ⊢
  constructor <;> linarith only [he.1,he.2]

lemma loss_first : loss 0.55564 ≤ 0.03361 := by
  have h₁ : -0.811122 ≤ log (444360/1000000) := by
    have h := term_bounds 444360 1000000 51998955 51998982 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    have hl := log_from_term h.1 h.2
    norm_num at hl ⊢
    linarith only [hl.1,hl.2,log_two_gt_d9,log_two_lt_d9]
  have h₂ : log (930545/1000000) ≤ -0.071983 := by
    have h := term_bounds 930545 1000000 9663899 9663926 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    have hl := log_from_term h.1 h.2
    norm_num at hl ⊢
    linarith only [hl.1,hl.2,log_two_gt_d9,log_two_lt_d9]
  norm_num [loss] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

lemma loss_last : loss 0.68388 ≤ 0.0624 := by
  have h₁ : -1.151635 ≤ log (316120/1000000) := by
    have h := term_bounds 316120 1000000 52521927 52521954 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    have hl := log_from_term h.1 h.2
    norm_num at hl ⊢
    linarith only [hl.1,hl.2,log_two_gt_d9,log_two_lt_d9]
  have h₂ : log (914515/1000000) ≤ -0.08936 := by
    have h := term_bounds 914515 1000000 11790029 11790056 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    have hl := log_from_term h.1 h.2
    norm_num at hl ⊢
    linarith only [hl.1,hl.2,log_two_gt_d9,log_two_lt_d9]
  norm_num [loss] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end
end Solution.Arms
