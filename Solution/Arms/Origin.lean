import Solution.Arms.Binary
import Solution.Arms.Mass

/-!
# The cell containing the origin

Suppose each arm weighs a and the shared origin weighs q.
The cell keeps amounts x and y of the two arms, with x no larger
than y. Charge the mutual information between the two indicators
in that cell, and the cost of recognizing the cell when the arm
with less retained mass is hidden.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section


def diagonal (q x : ℝ) := 2 * term (q+x) - term (q+2*x) - term q

lemma diag_bound : 0.38735 ≤ diagonal q a := by
  rw [diagonal,show q+a = 610702/1000000 by norm_num [q,a],
    show q+2*a = 1 by norm_num [q,a],show term 1 = 0 by simp [term]]
  unfold q
  linarith only [center.2,firstComp.1]

lemma lump_bound : 0.57695 ≤ mix q a := by
  rw [mix,show q+a = 610702/1000000 by norm_num [q,a]]
  unfold q a
  linarith only [first.1,center.1,firstComp.2]

lemma price1 : 0.1725 ≤ mix 0.03 (a+q-0.03) := by
  rw [mix,show a+q-0.03 = 580702/1000000 by norm_num [q,a],
    show 0.03 + 580702/1000000 = (610702/1000000 : ℝ) by norm_num]
  rw [show (0.03 : ℝ) = 30000/1000000 by norm_num]
  linarith only [step1.1,rest1.1,firstComp.2]

lemma price5 : 0.43645 ≤ mix 0.12 (a+q-0.12) := by
  rw [mix,show a+q-0.12 = 490702/1000000 by norm_num [q,a],
    show 0.12 + 490702/1000000 = (610702/1000000 : ℝ) by norm_num]
  rw [show (0.12 : ℝ) = 120000/1000000 by norm_num]
  linarith only [step5.1,rest5.1,firstComp.2]

lemma price2 : 0.2986 ≤ mix 0.065 (a+q-0.065) := by
  rw [mix,show a+q-0.065 = 545702/1000000 by norm_num [q,a],
    show 0.065 + 545702/1000000 = (610702/1000000 : ℝ) by norm_num]
  rw [show (0.065 : ℝ) = 65000/1000000 by norm_num]
  linarith only [step2.1,rest2.1,firstComp.2]

lemma price3 : 0.3928 ≤ mix 0.1 (a+q-0.1) := by
  rw [mix,show a+q-0.1 = 510702/1000000 by norm_num [q,a],
    show 0.1 + 510702/1000000 = (610702/1000000 : ℝ) by norm_num]
  rw [show (0.1 : ℝ) = 100000/1000000 by norm_num]
  linarith only [step3.1,rest3.1,firstComp.2]

lemma price4 : 0.567 ≤ mix 0.21 (a+q-0.21) := by
  rw [mix,show a+q-0.21 = 400702/1000000 by norm_num [q,a],
    show 0.21 + 400702/1000000 = (610702/1000000 : ℝ) by norm_num]
  rw [show (0.21 : ℝ) = 210000/1000000 by norm_num]
  linarith only [step4.1,rest4.1,firstComp.2]

lemma diagonal_slope {x : ℝ} (hx : 0 ≤ x) (ha : x ≤ a) :
    diagonal q a ≤ diagonal q x + 1.43*(a-x) := by
  have hq := positive
  have h : 1.43*x - diagonal q x ≤ 1.43*a - diagonal q a := by
    apply increasing ha (fun t => 1.43*t - diagonal q t)
    intro t ht hu
    have hp := hx.trans ht
    have h₁ : 0 < q + t := by positivity
    have h₂ : 0 < q + 2*t := by positivity
    have h₃ := (dterm h₁).comp t ((hasDerivAt_id' t).const_add q)
    have h₄ := (dterm h₂).comp t (((hasDerivAt_id' t).const_mul 2).const_add q)
    have hd := ((hasDerivAt_id' t).const_mul 1.43).sub
      (((h₃.const_mul 2).sub h₄).sub_const (term q))
    refine ⟨_,hd,?_⟩
    have hl := log_le_log h₂ (show q+2*t ≤ 41/25*(q+t) by unfold q; unfold a at hu; linarith)
    rw [log_mul (by norm_num) h₁.ne'] at hl
    have h₅ := log_le_log (by norm_num : (0:ℝ) < (41/25)^7)
      (by norm_num : (41/25:ℝ)^7 ≤ 2^5)
    rw [log_pow,log_pow] at h₅
    norm_num at h₅
    have hl₂ := log_pos one_lt_two
    field_simp
    linarith only [hl,h₅,hl₂]
  linarith only [h]

lemma diagonal_le {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    diagonal q x ≤ mix x (q+y) - mix x q := by
  have ht := mix_mono hx (add_pos_of_pos_of_nonneg positive hx) (add_le_add_right hy q)
  rw [mix,mix,show x+(q+x) = q+2*x by ring] at ht
  rw [diagonal,mix,mix,add_comm x q]
  linarith only [ht]

end
end Solution.Arms
