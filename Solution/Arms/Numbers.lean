import Solution.Arms.Binary
import Solution.Certificate.Bits

/-!
# Rational bounds for individual entropy terms
-/

namespace Solution.Arms
open Certificate
noncomputable section

lemma term_bounds (i d l u : ℕ) (hd : 0 < d) (hi : i ≤ d)
    (hl : l*d*2^32 ≤ i * lower 32 d i * 100000000)
    (hu : i * upper 32 d i * 100000000 ≤ u*d*2^32) :
    l/100000000 ≤ term ((i:ℝ)/d) ∧ term ((i:ℝ)/d) ≤ u/100000000 := by
  have hb := log_bounds hd 32 i hi
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr hl
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr hu
  have h₃ := mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg (α := ℝ) i)
  have h₄ := mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg (α := ℝ) i)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₁ h₂ h₃ h₄
  unfold term
  constructor
  · field_simp
    linarith only [h₁,h₃]
  · field_simp
    linarith only [h₂,h₄]

lemma center :
    0.48160827 ≤ term (221404 / 1000000) ∧ term (221404 / 1000000) ≤ 0.48160842 := by
  have h := term_bounds 221404 1000000 48160827 48160842 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

lemma first :
    0.52985520 ≤ term (389298 / 1000000) ∧ term (389298 / 1000000) ≤ 0.52985535 := by
  have h := term_bounds 389298 1000000 52985520 52985535 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

lemma firstComp :
    0.43448968 ≤ term (610702 / 1000000) ∧ term (610702 / 1000000) ≤ 0.43448983 := by
  have h := term_bounds 610702 1000000 43448968 43448983 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

lemma baseTerm :
    0.40314413 ≤ term (144400 / 1000000) ∧ term (144400 / 1000000) ≤ 0.40314428 := by
  have h := term_bounds 144400 1000000 40314413 40314428 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

lemma rateTerm :
    0.12381594 ≤ term (910000 / 1000000) ∧ term (910000 / 1000000) ≤ 0.12381609 := by
  have h := term_bounds 910000 1000000 12381594 12381609 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

lemma step1 :
    0.15176561 ≤ term (30000 / 1000000) ∧ term (30000 / 1000000) ≤ 0.15176811 := by
  have h := term_bounds 30000 1000000 15176561 15176811 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

lemma rest1 :
    0.45534471 ≤ term (580702 / 1000000) ∧ term (580702 / 1000000) ≤ 0.45534721 := by
  have h := term_bounds 580702 1000000 45534471 45534721 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

lemma step5 :
    0.36706604 ≤ term (120000 / 1000000) ∧ term (120000 / 1000000) ≤ 0.36706854 := by
  have h := term_bounds 120000 1000000 36706604 36706854 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

lemma rest5 :
    0.50398947 ≤ term (490702 / 1000000) ∧ term (490702 / 1000000) ≤ 0.50399197 := by
  have h := term_bounds 490702 1000000 50398947 50399197 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

lemma step2 :
    0.25632167 ≤ term (65000 / 1000000) ∧ term (65000 / 1000000) ≤ 0.25632248 := by
  have h := term_bounds 65000 1000000 25632167 25632248 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

lemma rest2 :
    0.47684239 ≤ term (545702 / 1000000) ∧ term (545702 / 1000000) ≤ 0.47684254 := by
  have h := term_bounds 545702 1000000 47684239 47684254 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

lemma step3 :
    0.33219273 ≤ term (100000 / 1000000) ∧ term (100000 / 1000000) ≤ 0.33219288 := by
  have h := term_bounds 100000 1000000 33219273 33219288 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

lemma rest3 :
    0.49509813 ≤ term (510702 / 1000000) ∧ term (510702 / 1000000) ≤ 0.49509828 := by
  have h := term_bounds 510702 1000000 49509813 49509828 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

lemma step4 :
    0.47282307 ≤ term (210000 / 1000000) ∧ term (210000 / 1000000) ≤ 0.47282322 := by
  have h := term_bounds 210000 1000000 47282307 47282322 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

lemma rest4 :
    0.52868550 ≤ term (400702 / 1000000) ∧ term (400702 / 1000000) ≤ 0.52868565 := by
  have h := term_bounds 400702 1000000 52868550 52868565 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end
end Solution.Arms
