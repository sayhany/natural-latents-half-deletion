import Solution.Spectrum.Rounding
import stoch_to_det.NVarAllDeletion

/-!
# The rounding theorem in entropy form

For any finite latent A and observation X, a deterministic function of X
can attain conditional total correlation plus code entropy bounded by an
absolute multiple of I(A,X) plus the total correlation given A.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

open FiniteInfo

variable {Ω β γ ι : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
    {m : Ω → ℝ}

def associated (hm : IsPMF m) (Y : Ω → ι) (A : Ω → β) : NLatent (push Y m) where
  ι := β
  fin := inferInstance
  dec := inferInstance
  prior := push A m
  comp b := push Y (slice m A b)
  prior_isPMF := isPMF_push hm
  comp_isPMF b := isPMF_push (slice_pmf hm A b)
  mixture y := by
    simpa only [push, sum_filter, mul_ite, mul_one, mul_zero] using
      sum_slices hm A (fun _ x => if Y x = y then 1 else 0)

lemma chain (hm : IsPMF m) (Y : Ω → ι) (A : Ω → β) (G : Ω → γ) :
    condH (fun w => (Y w, A w)) G m =
      condH Y (fun w => (A w, G w)) m + condH A G m := by
  have he : Hvar (fun w => (Y w, A w, G w)) m =
      Hvar (fun w => ((Y w, A w), G w)) m :=
    Hvar_equiv hm (fun w => ((Y w, A w), G w)) (Equiv.prodAssoc _ _ _)
  unfold condH
  linarith only [he]

lemma conditional_twice (hm : IsPMF m) (Y : Ω → ι) (A : Ω → β) (G : Ω → γ) :
    condH Y (fun w => (A w, G w)) m =
      ∑ b, push G m b * condH Y A (slice m G b) := by
  rw [eq_sub_iff_add_eq.mpr (chain hm Y A G).symm, conditional hm, conditional hm]
  simp only [condH, mul_sub, sum_sub_distrib]

lemma agree_entropy {f g : Ω → β} (h : ∀ w, m w ≠ 0 → f w = g w) :
    Hvar f m = Hvar g m := by
  suffices push f m = push g m by rw [Hvar, Hvar, this]
  funext b
  rw [push, push, sum_filter, sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases hw : m w = 0
  · simp [hw]
  · rw [h w hw]

lemma agree_conditional (Y : Ω → ι) {f g : Ω → β} (h : ∀ w, m w ≠ 0 → f w = g w) :
    condH Y f m = condH Y g m := by
  rw [condH, condH, agree_entropy h]
  exact congrArg (fun a => a - Hvar g m) (agree_entropy fun w hw =>
    Prod.ext rfl (h w hw))

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

def input (m : Ω → ℝ) (Y : Ω → Words n α) (A : Ω → β) :=
  Hvar Y m + (∑ i, condH (fun w => Y w i) A m) - 2 * condH Y A m

def output (m : Ω → ℝ) (Y : Ω → Words n α) (D : Ω → β) :=
  2 * Hvar D m + (∑ i, condH (fun w => Y w i) D m) - Hvar Y m

lemma input_eq (hm : IsPMF m) (Y : Ω → Words n α) (A : Ω → β) :
    budget (associated hm Y A) = log 2 * input m Y A := by
  let V := associated hm Y A
  have h : ∑ v, V.prior v * H (V.comp v) = condH Y A m := (conditional hm A Y).symm
  have h' (i : Fin n) : ∑ v, V.prior v * H (marg (V.comp v) i) =
      condH (fun w => Y w i) A m := by
    rw [conditional hm A]
    change (∑ v, push A m v * H (push (coordinateView i) (push Y (slice m A v)))) = _
    simp only [push_push]
    rfl
  unfold input
  change budget V = _
  rw [budget]
  simp only [mul_add, sum_add_distrib, mixture_entropy, h]
  have ht : ∑ v, V.prior v * total (V.comp v) =
      log 2 * ((∑ i, condH (fun w => Y w i) A m) - condH Y A m) := by
    simp_rw [fun v => total_entropy (V.comp_isPMF v), mul_left_comm (V.prior _) (log 2)]
    rw [← mul_sum]
    congr 1
    simp only [mul_sub, sum_sub_distrib, h, mul_sum]
    rw [sum_comm]
    simp_rw [h']
  rw [ht]
  unfold Hvar
  ring

lemma output_eq (m : Ω → ℝ) (Y : Ω → Words n α) (d : Words n α → β) :
    output m Y (d ∘ Y) = charge (push Y m) d := by
  simp only [output, charge, Hvar, push_push, condH_push_source]
  rfl

lemma posterior_eq (hm : IsPMF m) (Y : Ω → Words n α) (A : Ω → β) :
    (∑ x, push Y m x * Spectrum.info (associated hm Y A) x) =
      log 2 * (Hvar Y m - condH Y A m) := by
  rw [Spectrum.info_mean,mixture_entropy,conditional hm A]
  rfl

theorem round [Inhabited α] (hm : IsPMF m) (Y : Ω → Words n α) (A : Ω → β)
    {d : Words n α → Words n α} (hd : Optimal (push Y m) d) :
    output m Y (d ∘ Y) ≤ 4.6 * input m Y A + 2 * (Hvar Y m - condH Y A m) := by
  have hh := Spectrum.rounding (associated hm Y A) hd
  rw [regret_eq (isPMF_push hm), input_eq hm, posterior_eq hm, ← output_eq] at hh
  exact le_of_mul_le_mul_left (by linarith only [hh]) (log_pos one_lt_two)

def inCell (m : Ω → ℝ) (Y : Ω → Words n α) (A : Ω → β) (G : Ω → γ) :=
  condH Y G m + (∑ i, condH (fun w => Y w i) (fun w => (A w, G w)) m) -
    2 * condH Y (fun w => (A w, G w)) m

def outCell (m : Ω → ℝ) (Y : Ω → Words n α) (D : Ω → β) (G : Ω → γ) :=
  2 * condH D G m + (∑ i, condH (fun w => Y w i) (fun w => (D w, G w)) m) -
    condH Y G m

lemma input_mean (hm : IsPMF m) (Y : Ω → Words n α) (A : Ω → β) (G : Ω → γ) :
    ∑ c, push G m c * input (slice m G c) Y A = inCell m Y A G := by
  unfold input inCell
  simp only [conditional_twice hm, conditional hm G, mul_add, mul_sub, mul_sum,
    sum_sub_distrib, sum_add_distrib, mul_left_comm (push G m _) (2 : ℝ)]
  rw [sum_comm (f := fun c i => push G m c * condH (fun w => Y w i) A (slice m G c))]

lemma output_mean (hm : IsPMF m) (Y : Ω → Words n α) (D : Ω → β) (G : Ω → γ) :
    ∑ c, push G m c * output (slice m G c) Y D = outCell m Y D G := by
  unfold output outCell
  simp only [conditional_twice hm, conditional hm G, mul_add, mul_sub, mul_sum,
    sum_sub_distrib, sum_add_distrib, mul_left_comm (push G m _) (2 : ℝ)]
  rw [sum_comm (f := fun c i => push G m c * condH (fun w => Y w i) D (slice m G c))]

/-- Refine a deterministic coarse code G, paying for only the conditional
entropy of the refinement. -/
theorem conditional_round [Inhabited α] (hm : IsPMF m) (Y : Ω → Words n α) (A : Ω → β)
    (G : Ω → γ) :
    ∃ f : γ → Words n α → Words n α,
      outCell m Y (fun w => f (G w) (Y w)) G ≤
        4.6 * inCell m Y A G + 2 * condMI A Y G m := by
  choose f hf using fun c => optimal_exists (push Y (slice m G c))
  let D := fun w => f (G w) (Y w)
  refine ⟨f, ?_⟩
  have he : condMI A Y G m =
      ∑ c, push G m c * (Hvar Y (slice m G c) - condH Y A (slice m G c)) := by
    rw [condMI_comm hm,condMI_eq_condH_sub_pair hm,conditional hm G,conditional_twice hm]
    simp only [mul_sub,sum_sub_distrib]
  rw [← output_mean hm, ← input_mean hm, he, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro c _
  by_cases hc : push G m c = 0
  · simp [hc]
  rw [mul_left_comm (4.6:ℝ),mul_left_comm (2:ℝ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ ((isPMF_push (f := G) hm).nonneg c)
  have ha (w : Ω) (hw : slice m G c w ≠ 0) : D w = (f c ∘ Y) w := by
    simp only [D, (slice_support hm hc hw).1, Function.comp_apply]
  have he : output (slice m G c) Y D = output (slice m G c) Y (f c ∘ Y) := by
    simp only [output, agree_entropy ha, fun i => agree_conditional (fun w => Y w i) ha]
  exact he.le.trans (round (slice_pmf hm G c) Y A (hf c))

end
end Solution.Rounding
