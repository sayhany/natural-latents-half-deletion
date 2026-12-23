import Solution.Moments.Midpoint

/-!
# Cell bounds and their averages

All pair moments in the two test quantities are evaluated under the
product of the conditional marginals. This makes their block moments
explicit while the cell odds argument pays for them in total correlation.
-/

namespace Solution.Signals
open stoch_to_det Finset Real
noncomputable section

variable {n : ℕ} {r p : Cube n → ℝ} {s : ℝ} {S : Finset (Fin n)}

def loadTest (S : Finset (Fin n)) (r : Cube n → ℝ) :=
  avg (pair (tensor (marg r))) (weight S)

def loadMid (S : Finset (Fin n)) (r : Cube n → ℝ) :=
  avg (pair (tensor (marg r))) (fun z => weight S z * mid univ z ^ 2)

lemma loadTest_lower (hr : IsPMF r) (hs : S.card ≤ Sᶜ.card) :
    4 * S.card * Sᶜ.card - 8 * Sᶜ.card * deficit r ≤ loadTest S r := by
  rw [loadTest, weight_mean (marg_pmf hr)]
  have ha : (S.card:ℝ) ≤ Sᶜ.card := by exact_mod_cast hs
  have h₀ : 0 ≤ moment (marg r) Sᶜ 2 :=
    avg_nonneg (pair_pmf (tensor_pmf (marg_pmf hr))) fun _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_right (second_lower hr S) h₀,
    mul_le_mul_of_nonneg_left (second_lower hr Sᶜ) (Nat.cast_nonneg (α := ℝ) S.card),
    mul_le_mul_of_nonneg_left (second_le (marg_pmf hr) Sᶜ) (loss_nn hr S),
    mul_le_mul_of_nonneg_right ha (loss_nn hr Sᶜ),
    congrArg (fun v => (Sᶜ.card:ℝ) * v) (loss_split r S)]

lemma loadMid_le (hr : IsPMF r) (S : Finset (Fin n)) :
    loadMid S r ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, 4 * midMoment (marg r) (remaining i j) := by
  rw [loadMid, mixed_mid (marg_pmf hr)]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have he := mul_le_mul (energy_le (marg_pmf hr) i) (energy_le (marg_pmf hr) j)
    (energy_nn (marg_pmf hr) j) zero_le_two
  apply mul_le_mul_of_nonneg_right (by linarith only [he])
  exact avg_nonneg (pair_pmf (tensor_pmf (marg_pmf hr))) fun _ => sq_nonneg _

def margin (n : ℕ) (s : ℝ) := 9/5 - s ^ 2 * ((6 * (n:ℝ) - 4) / 4)

lemma hard_cell_estimate (hr : IsPMF r) (hc : IsCell (signal n s) r) (S : Finset (Fin n)) :
    39/50 * (s^4/9 * (margin n s * loadTest S r - 2 * s^2 * loadMid S r)) ≤
      4 * log 2 * tc r := by
  let W := pair (tensor (marg r))
  have he := avg_mono (pair_pmf (tensor_pmf (marg_pmf hr))) (odds_test S s)
  rw [avg_scale, avg_minus, avg_scale, avg_scale] at he
  apply le_trans _ (contrast_cost S hr hc)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold margin loadTest loadMid
  linarith only [mul_le_mul_of_nonneg_left (weight_fourth (marg_pmf hr) S) (sq_nonneg s)]

def over (V : NLatent p) (f : (Cube n → ℝ) → ℝ) :=
  avg V.prior (fun v => f (V.comp v))

lemma loadTest_mean (V : NLatent p) (hs : S.card ≤ Sᶜ.card) :
    4 * S.card * Sᶜ.card - 8 * Sᶜ.card * over V deficit ≤ over V (loadTest S) := by
  have he := avg_mono V.prior_isPMF (fun v => loadTest_lower (V.comp_isPMF v) hs)
  rw [avg_minus, avg_fix V.prior_isPMF, avg_scale] at he
  exact he

lemma mid_mean (V : NLatent (signal n s)) (S : Finset (Fin n)) :
    over V (fun r => midMoment (marg r) S) ≤ S.card + (S.card:ℝ) ^ 2 * s ^ 2 -
      17/40 * S.card + over V deficit + 28 * S.card * over V tc := by
  have he := avg_mono V.prior_isPMF (fun v => midMoment_le (V.comp_isPMF v) S)
  rw [avg_plus, avg_plus, avg_minus, avg_fix V.prior_isPMF, avg_scale] at he
  have h : avg V.prior (fun v => squareMean (V.comp v) S) = squareMean (signal n s) S :=
    mean_view V (fun x => block S x ^ 2)
  apply he.trans
  rw [h]
  exact add_le_add_left (add_le_add_left (sub_le_sub_right (signal_square S s) _) _) _

lemma loadMid_mean (V : NLatent (signal n s)) (S : Finset (Fin n)) {b : ℝ}
    (h : ∀ i j : Fin n, i ≠ j → over V (fun r => midMoment (marg r) (remaining i j)) ≤ b) :
    over V (loadMid S) ≤ 4 * S.card * Sᶜ.card * b := by
  have ht := avg_mono V.prior_isPMF (fun v => loadMid_le (V.comp_isPMF v) S)
  rw [avg_sum V.prior S (fun i v => ∑ j ∈ Sᶜ, 4 * midMoment (marg (V.comp v)) (remaining i j))]
    at ht
  apply ht.trans
  rw [show 4 * S.card * Sᶜ.card * b = ∑ _i ∈ S, ∑ _j ∈ Sᶜ, 4 * b by simp; ring]
  apply sum_le_sum
  intro i hi
  rw [avg_sum V.prior Sᶜ (fun j v => 4 * midMoment (marg (V.comp v)) (remaining i j))]
  apply sum_le_sum
  intro j hj
  rw [avg_scale]
  exact mul_le_mul_of_nonneg_left (h i j (by rintro rfl; simp [hi] at hj)) (by norm_num)

lemma test_mean {β : Type} [Fintype β] [DecidableEq β] (code : Cube n → β) (s : ℝ)
    (S : Finset (Fin n)) :
    let V := NLatent.ofFunction (signal_pmf n s) code
    39/50 * (s^4/9 * (margin n s * over V (loadTest S) - 2 * s^2 * over V (loadMid S))) ≤
      4 * log 2 * over V tc := by
  intro V
  have he (v : V.ι) : V.prior v *
      (39/50 * (s^4/9 * (margin n s * loadTest S (V.comp v) - 2 * s^2 * loadMid S (V.comp v)))) ≤
      V.prior v * (4 * log 2 * tc (V.comp v)) := by
    by_cases hv : V.prior v = 0
    · simp [hv]
    exact mul_le_mul_of_nonneg_left (hard_cell_estimate (V.comp_isPMF v)
      (isCell_ofFunction (signal_pmf n s) code v hv) S) (V.prior_isPMF.nonneg v)
  have hh := sum_le_sum (s := univ) fun v _ => he v
  change avg V.prior (fun v => 39/50 * (s^4/9 * (margin n s * loadTest S (V.comp v) -
    2 * s^2 * loadMid S (V.comp v)))) ≤ avg V.prior (fun v => 4 * log 2 * tc (V.comp v)) at hh
  rw [avg_scale, avg_scale, avg_scale, avg_minus, avg_scale, avg_scale] at hh
  exact hh

end
end Solution.Signals
