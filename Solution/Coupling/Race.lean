import Solution.Coupling.Scoring
import stoch_to_det.SharedRace

/-!
# A finite distribution on deterministic functions

Push the upstream shared Gumbel race forward to the finite set of maps.
For each input, strict clock victories provide the correct lower bounds
on the output probabilities. Their sum is one, so every bound is exact.
The same map distribution works for every input law.
-/

namespace Solution.Coupling
open stoch_to_det Finset SharedRace MeasureTheory
noncomputable section

variable {Ω L : Type} [Fintype Ω] [DecidableEq Ω] [Fintype L] [DecidableEq L] [Nonempty L]

lemma clock_wins {q e : L → ℝ} {a : L} (hq : ∀ i, 0 < q i) (he : ∀ i, 0 < e i)
    (hw : strictClockWin q a e) :
    weightedLexWinner q (fun i => -Real.log (e i)) = a := by
  let b := weightedLexWinner q (fun i => -Real.log (e i))
  by_contra hn
  have hlt : Real.log (e a / q a) < Real.log (e b / q b) :=
    Real.log_lt_log (div_pos (he a) (hq a)) (hw b hn)
  rw [Real.log_div (he a).ne' (hq a).ne',Real.log_div (he b).ne' (hq b).ne'] at hlt
  have ht : Real.log (q a) + -Real.log (e a) ≤ Real.log (q b) + -Real.log (e b) :=
    lexMax_max (fun z i => Real.log (q i) + z i) (fun i => -Real.log (e i)) a
  linarith only [ht,hlt]

lemma winner_lower {q : L → ℝ} (hq : IsPMF q) (hpos : ∀ a, 0 < q a) (a : L) :
    q a ≤ ∫ z, (if weightedLexWinner q z = a then (1 : ℝ) else 0) ∂seedLaw L := by
  let _ : MeasurableSpace L := ⊤
  let S := {z | weightedLexWinner q z = a}
  have hm : Measurable (weightedLexWinner q) := by
    apply measurable_lexMax
    intro i
    exact measurable_const.add (measurable_pi_apply i)
  have hs : MeasurableSet S := (measurableSet_singleton a).preimage hm
  have hfun : (fun z => if weightedLexWinner q z = a then (1:ℝ) else 0) =
      S.indicator (1 : (L → ℝ) → ℝ) := by funext z; simp [S,Set.indicator]
  rw [hfun,integral_indicator_one hs,measureReal_def]
  suffices ENNReal.ofReal (q a) ≤ seedLaw L S by
    exact (ENNReal.toReal_ofReal (hq.nonneg a)).symm.le.trans
      (ENNReal.toReal_mono (measure_ne_top (seedLaw L) S) this)
  have hF : Measurable (fun e : L → ℝ => fun i => -Real.log (e i)) :=
    measurable_pi_lambda _ (fun i => (Real.measurable_log.comp (measurable_pi_apply i)).neg)
  rw [seedLaw,Measure.map_apply hF hs,← pi_exp_strictClockWin q hpos (one hq)]
  apply measure_mono_ae
  filter_upwards [ae_clockLaw_pos (κ := L)] with e he
  exact fun hw => clock_wins hpos he hw

def race (k : Ω → L → ℝ) (g : Ω → L) :=
  ∫ z, (if sharedWinner k z = g then (1:ℝ) else 0) ∂seedLaw L

lemma race_expect (k : Ω → L → ℝ) (u : (Ω → L) → ℝ) :
    ∑ g, race k g * u g = ∫ z, u (sharedWinner k z) ∂seedLaw L := by
  let _ : MeasurableSpace L := ⊤
  have hm : Measurable (sharedWinner k) := by
    apply measurable_pi_lambda
    intro x
    apply measurable_lexMax
    intro i
    exact measurable_const.add (measurable_pi_apply i)
  have hi (g : Ω → L) : Integrable (fun z => (if sharedWinner k z = g then (1:ℝ) else 0) * u g)
      (seedLaw L) := by
    let S := {z | sharedWinner k z = g}
    have hs : MeasurableSet S := (measurableSet_singleton g).preimage hm
    have he : (fun z => (if sharedWinner k z = g then (1:ℝ) else 0) * u g) =
        S.indicator (fun _ => u g) := by funext z; simp [Set.indicator,S]
    rw [he]
    exact (integrable_const _).indicator hs
  simp only [race,← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp

lemma race_pmf (k : Ω → L → ℝ) : IsPMF (race k) := by
  refine ⟨fun g => integral_nonneg fun z => by split <;> norm_num,?_⟩
  simpa [mass] using race_expect k (fun _ => 1)

lemma race_draw {k : Ω → L → ℝ} (hk : ∀ x, IsPMF (k x)) (hpos : ∀ x a, 0 < k x a)
    (x : Ω) : push (fun g => g x) (race k) = k x := by
  have hr : IsPMF (push (fun g => g x) (race k)) := isPMF_push (race_pmf k)
  have h (a) (_ : a ∈ univ) : k x a ≤ push (fun g => g x) (race k) a := by
    have ht := race_expect k (fun g => if g x = a then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at ht
    rw [push,sum_filter,ht]
    exact winner_lower (hk x) (hpos x) a
  exact funext fun a => ((sum_eq_sum_iff_of_le h).mp ((one (hk x)).trans (one hr).symm)
    a (mem_univ _)).symm

lemma race_entropy {k : Ω → L → ℝ} (hk : ∀ x, IsPMF (k x)) (hpos : ∀ x a, 0 < k x a)
    {μ : Ω → ℝ} (hμ : IsPMF μ) :
    ∑ f, race k f * Hvar f μ ≤ 2 * MI Prod.fst Prod.snd (posteriorJoint μ k) +
      categoricalMismatch μ k := by
  rw [race_expect k (fun f => Hvar f μ)]
  exact hasSharedRaceBound μ k hμ (fun x _ => hk x) (fun x _ => hpos x)

end
end Solution.Coupling
