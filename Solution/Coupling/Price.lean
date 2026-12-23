import Solution.Coupling.Refinement
import Solution.Coupling.Rates
import Solution.BlockReplica

/-!
# Pricing the two compression errors

When a bit in either direction costs a, weight the capped divergence
by a/ln 2, rejection by four and separation by two. This pays for
both the accepted information and the mismatch on sampling.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Replicas
noncomputable section

variable {n m : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Inhabited α]
  {p : Source n α → ℝ} (V : NLatent p)

omit [Inhabited α] in
lemma weighted (a : ℝ) (ha : 0 < a) :
    ∃ g : Plan V, ∃ U, Selected V g U ∧
      a * (loss V g U + side V g U) + 2 * (separation V g + 2 * discrepancy V g) ≤
        (2 * a + fee a) * V.replicaDefect := by
  have h := Real.log_pos one_lt_two
  obtain ⟨P,hP⟩ := rates a ha
  obtain ⟨g,hg⟩ := select_groups V P (div_pos ha h).le
  obtain ⟨U,hU⟩ := select_sample V g
  refine ⟨g,U,hU,?_⟩
  have h₁ : a/Real.log 2 * meanCost V g = a*(meanCost V g / Real.log 2) := by field_simp
  have h₂ : (a/Real.log 2+P.A+1.951*P.B+7.804)*(Real.log 2 * V.replicaDefect) =
      (a + (P.A+1.951*P.B+7.804)*Real.log 2)*V.replicaDefect := by field_simp; ring
  have hd : 0 ≤ V.replicaDefect := condMI_nonneg V.replicaLaw_isPMF _ _ _
  linarith only [h₁,h₂,hg,mul_le_mul_of_nonneg_left hU.cost ha.le,mul_le_mul_of_nonneg_right hP hd]

variable [Nonempty (DeletionSet n m)]

def weight (n : ℕ) := max ((n:ℝ) - 1) 1

def directPrice (n : ℕ) := max (weight n + 8) (2 * weight n + 4) + fee (weight n)

lemma direct_nn : 0 ≤ directPrice n := by
  have : 0 < weight n := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact add_nonneg (le_max_of_le_left (by positivity)) (fee_nn _)

lemma charge_direct (hn : 0 < n) :
    deletionMaxT (m := m) p ≤ V.deletionMaxScore (m := m) +
      directPrice n * V.replicaDefect := by
  have ha : 0 < weight n := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨g,U,hU,hg⟩ := weighted V _ ha
  have ht := direct_average V g hU (m := m) ⟨0,hn⟩
  have hx := mul_le_mul_of_nonneg_right (show (n:ℝ)-1 ≤ weight n from le_max_left _ _)
    (show 0 ≤ loss V g U from condMI_nonneg (experiment_pmf V g) _ _ _)
  change _ ≤ conditionalTC V + worstFor m V + _
  rw [directPrice]
  rcases le_total (weight n) 4 with h|h
  · rw [max_eq_left (by linarith)]
    linarith only [hg,ht,hx,hU.observe,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hU.high)]
  rw [max_eq_right (by linarith)]
  linarith only [hg,ht,hx,hU.observe,mul_nonneg (sub_nonneg.mpr h) hU.low]

lemma charge_refined :
    deletionMaxT (m := m) p ≤ worstFor m V + 4.6 * conditionalTC V + 29.6019 * V.replicaDefect := by
  obtain ⟨g,U,hU,hg⟩ := weighted V 7.6 (by norm_num)
  rw [show fee 7.6 = 10.4019 by norm_num [fee]] at hg
  linarith only [hg,refine_average V g hU (m := m),hU.observe]

def price (n : ℕ) := min (directPrice n) 29.6019

lemma price_nn : 0 ≤ price n := le_min direct_nn (by norm_num)

lemma charge (hn : 0 < n) :
    deletionMaxT (m := m) p ≤ V.deletionMaxScore (m := m) +
      price n * (conditionalTC V + V.replicaDefect) := by
  have ht : 0 ≤ conditionalTC V := V.deletionConditionalTC_nonneg
  rw [price]
  rcases le_total (directPrice n) 29.6019 with h|h
  · rw [min_eq_left h]
    linarith only [charge_direct V hn (m := m),mul_nonneg (direct_nn (n := n)) ht]
  rw [min_eq_right h]
  change _ ≤ conditionalTC V + worstFor m V + _
  linarith only [ht,charge_refined V (m := m)]

theorem upper (hp : IsPMF p) (hpos : 0 < m) (hm : m ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (h : (m : ℝ) + n * price n ≤ m * c) :
    deletionMaxT (m := m) p ≤ c * deletionMaxTau (m := m) p := by
  let : Nonempty (NLatent p) := ⟨NLatent.const hp⟩
  rw [deletionMaxTau,Real.mul_iInf_of_nonneg hc]
  apply le_ciInf
  intro U
  have h₀ : 0 < (m : ℝ) := by exact_mod_cast hpos
  have hn : 0 ≤ price n := price_nn
  apply le_of_mul_le_mul_left _ h₀
  apply (mul_le_mul_of_nonneg_left (charge U (m := m) (hpos.trans_le hm)) h₀.le).trans
  linarith only [mul_le_mul_of_nonneg_left (scaled_defect hm U) hn,
    mul_le_mul_of_nonneg_right h (U.deletionMaxScore_nonneg (m := m))]

omit [Nonempty (DeletionSet n m)] in
lemma half_price (hn : 2 ≤ n) : let k := ((n / 2 : ℕ) : ℝ)
    k + (n:ℝ) * price n ≤ k * 67.605 := by
  by_cases h : n ≤ 7
  · interval_cases n <;> norm_num [price,directPrice,weight,fee,min_def,max_def]
  let k := ((n / 2 : ℕ) : ℝ)
  have ha : (n:ℝ) ≤ 2 * k + 1 := by
    unfold k
    exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
  have hb : 4 ≤ k := by unfold k; exact_mod_cast (show 4 ≤ n / 2 by omega)
  have ht : price n ≤ 29.6019 := min_le_right _ _
  change k + (n:ℝ) * price n ≤ k * 67.605
  linarith only [ha,hb,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)]

omit [Nonempty (DeletionSet n m)] in
theorem half_upper [Nonempty (DeletionSet n (n / 2))] (hp : IsPMF p) (hn : 2 ≤ n) :
    deletionMaxT (m := n / 2) p ≤ 67.605 * deletionMaxTau (m := n / 2) p :=
  upper hp (by omega) (by omega) (by norm_num) (half_price hn)

end
end Solution.Coupling
