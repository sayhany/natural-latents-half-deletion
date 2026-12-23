import Solution.Coupling.Closure
import Solution.Coupling.Rows
import Solution.Rounding.Switch

/-!
# Sampling a posterior on a prescribed input law

Use any fixed reference prior when bounding the information of a
channel. This keeps the pointwise information costs unchanged when
the input is restricted to a region.
-/

namespace Solution.Spectrum
open stoch_to_det Finset Real Rounding
noncomputable section

open SharedRace
open Coupling (draw draw_pmf joint_draw)

variable {Ω β : Type} [Fintype Ω] [DecidableEq Ω] [Fintype β] [DecidableEq β]
  {μ : Ω → ℝ} {k : Ω → β → ℝ} {w : β → ℝ}

lemma race_information (hμ : IsPMF μ) (hk : ∀ x, IsPMF (k x)) :
    log 2 * MI Prod.fst Prod.snd (posteriorJoint μ k) =
      ∑ x, μ x * divg (k x) (posteriorMean μ k) := by
  have h := posteriorJoint_isPMF hμ hk
  have hj := logTwo_mul_MI_eq_kl h Prod.fst Prod.snd
  rw [show (fun z : Ω × β => (z.1,z.2)) = (fun z => z) from rfl,FiniteInfo.push_id,
    push_posteriorJoint_fst (fun x _ => hk x),push_posteriorJoint_snd,
    Fintype.sum_prod_type] at hj
  apply hj.trans
  apply sum_congr rfl
  intro x _
  rw [divg,mul_sum]
  apply sum_congr rfl
  intro b _
  change μ x * k x b * log (μ x * k x b / (μ x * posteriorMean μ k b)) = _
  rw [← mul_assoc]
  by_cases hh : μ x * k x b = 0
  · rw [hh,zero_mul,zero_mul]
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hh
  have ht : posteriorMean μ k b ≠ 0 := by
    have hl : μ x * k x b ≤ posteriorMean μ k b :=
      single_le_sum (fun i _ => mul_nonneg (hμ.nonneg i) ((hk i).nonneg b)) (mem_univ x)
    exact ((mul_nonneg (hμ.nonneg x) ((hk x).nonneg b)).lt_of_ne (Ne.symm hh) |>.trans_le hl).ne'
  rw [mul_div_mul_left _ _ h₁,log_div h₂ ht]

lemma race_bound (hμ : IsPMF μ) (hk : ∀ x, IsPMF (k x)) (hw : IsPMF w)
    (hs : ∀ x, AbsCont (k x) w) :
    log 2 * MI Prod.fst Prod.snd (posteriorJoint μ k) ≤
      ∑ x, μ x * divg (k x) w := by
  rw [race_information hμ hk]
  have hm : AbsCont (posteriorMean μ k) w := by
    intro b hb
    simp [posteriorMean,fun x => hs x b hb]
  have hd := divg_nonneg (posteriorMean_isPMF hμ hk) hw hm
  have he : (∑ x, μ x * divg (k x) w) - ∑ x, μ x * divg (k x) (posteriorMean μ k) =
      divg (posteriorMean μ k) w := by
    simp only [divg,← sum_sub_distrib,← mul_sub,sub_sub_sub_cancel_left,mul_sum]
    rw [sum_comm]
    simp only [posteriorMean,← mul_assoc,← sum_mul]
  exact sub_nonneg.mp (hd.trans_eq he.symm)

omit [DecidableEq Ω] [DecidableEq β] in
lemma mismatch_le (hμ : IsPMF μ) (k : Ω → β → ℝ) : categoricalMismatch μ k ≤ 1 := by
  have h (x) : μ x * (1 - ∑ b, k x b ^ 2) ≤ μ x := by
    exact mul_le_of_le_one_right (hμ.nonneg x)
      (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _))
  exact (sum_le_sum fun x _ => h x).trans_eq (one hμ)

variable {p : Ω → ℝ} (V : NLatent p)

def info (x : Ω) := divg (draw V x) V.prior

omit [DecidableEq Ω] in
lemma draw_support (x : Ω) : AbsCont (draw V x) V.prior := by
  intro j hj
  simp [draw,NLatent.post,hj]

lemma info_nn (x : Ω) : 0 ≤ info V x :=
  divg_nonneg (draw_pmf V x) V.prior_isPMF (draw_support V x)

lemma maps (E : Finset Ω) :
    ∃ r : (Ω → V.ι) → ℝ, IsPMF r ∧ (∀ x, push (fun f => f x) r = draw V x) ∧
      2 * log 2 * prob p E * (∑ f, r f * Hvar f (given p E)) ≤
        ∑ x ∈ E, p x * (4 * info V x + 2 * log 2) := by
  have : Nonempty V.ι := by
    by_contra! h
    have hh := one V.prior_isPMF
    simp at hh
  obtain ⟨r,hr,he,hh⟩ := Coupling.finite_race (draw_pmf V)
  refine ⟨r,hr,he,?_⟩
  have hp := mixture_pmf V
  have hq := given_pmf hp E
  rw [← given_mean hp E (fun x => 4*info V x + 2*log 2)]
  rw [mul_comm (2 * log 2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (prob_nn hp E)
  simp only [mul_add,mul_left_comm (given p E _) (4:ℝ),sum_add_distrib,← mul_sum,
    ← sum_mul,one hq,one_mul,info]
  have hs := add_le_add (le_refl (2 * MI Prod.fst Prod.snd
    (posteriorJoint (given p E) (draw V)))) (mismatch_le hq (draw V))
  linarith only [mul_le_mul_of_nonneg_left ((hh _ hq).trans hs) (log_pos one_lt_two).le,
    race_bound hq (draw_pmf V) V.prior_isPMF (draw_support V)]

end
end Solution.Spectrum
