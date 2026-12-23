import Solution.Coupling.Race
import Mathlib.Topology.Sequences

/-!
# Zero probabilities in the posterior

The label may have zero probability on many words. Smooth each row
toward the uniform law and pass to a subsequence of probability vectors
on the finite space of functions. Both the marginal constraints and
the entropy bounds pass to the limit.
-/

namespace Solution.Coupling
open stoch_to_det Finset SharedRace Filter Topology
noncomputable section

variable {Ω L : Type} [Fintype Ω] [DecidableEq Ω] [Fintype L] [DecidableEq L] [Nonempty L]

def smooth (k : Ω → L → ℝ) (n : ℕ) (x : Ω) (j : L) :=
  let t := 1/((n:ℝ)+1)
  (1-t)*k x j + t/(Fintype.card L : ℝ)

lemma smooth_positive {k : Ω → L → ℝ} (hk : ∀ x, IsPMF (k x)) (n : ℕ) (x : Ω) :
    IsPMF (smooth k n x) ∧ ∀ j, 0 < smooth k n x j := by
  have ht : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have hh (j) : 0 < smooth k n x j :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) ((hk x).nonneg j)) (by positivity)
  refine ⟨⟨fun j => (hh j).le,?_⟩,hh⟩
  have hc : 0 < (Fintype.card L : ℝ) := by positivity
  simp only [mass,smooth,sum_add_distrib,← mul_sum,one (hk x),mul_one,sum_const,card_univ,
    nsmul_eq_mul]
  field_simp
  ring

lemma smooth_limit (k : Ω → L → ℝ) : Tendsto (smooth k) atTop (𝓝 k) := by
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_pi_nhds.mpr
  intro j
  let f := fun t : ℝ => (1-t) * k x j + t/(Fintype.card L : ℝ)
  have hf : Continuous f := by unfold f; fun_prop
  have he : f 0 = k x j := by simp [f]
  exact he ▸ (hf.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat

def penalty (μ : Ω → ℝ) (k : Ω → L → ℝ) :=
  2 * (continuousEntropy (push Prod.fst (posteriorJoint μ k)) +
    continuousEntropy (push Prod.snd (posteriorJoint μ k)) -
    continuousEntropy (posteriorJoint μ k)) + categoricalMismatch μ k

lemma continuous_penalty (μ : Ω → ℝ) : Continuous (penalty (L := L) μ) := by
  have ht : Continuous (posteriorJoint (κ := L) μ) := by unfold posteriorJoint; fun_prop
  have h₁ := continuous_continuousEntropy.comp ((continuous_push_map Prod.fst).comp ht)
  have h₂ := continuous_continuousEntropy.comp ((continuous_push_map Prod.snd).comp ht)
  have h₃ := continuous_continuousEntropy.comp ht
  have h₄ : Continuous (categoricalMismatch (κ := L) μ) := by unfold categoricalMismatch; fun_prop
  exact (continuous_const.mul ((h₁.add h₂).sub h₃)).add h₄

lemma penalty_eq {μ : Ω → ℝ} (hμ : IsPMF μ) {k : Ω → L → ℝ} (hk : ∀ x, IsPMF (k x)) :
    penalty μ k = 2 * MI Prod.fst Prod.snd (posteriorJoint μ k) + categoricalMismatch μ k := by
  have hj := posteriorJoint_isPMF hμ hk
  simp only [penalty,MI,Hvar,FiniteInfo.push_id,H_eq_continuousEntropy (isPMF_push hj),
    H_eq_continuousEntropy hj]

theorem finite_race {k : Ω → L → ℝ} (hk : ∀ x, IsPMF (k x)) :
    ∃ r : (Ω → L) → ℝ, IsPMF r ∧ (∀ x, push (fun f => f x) r = k x) ∧
      ∀ μ, IsPMF μ → (∑ f, r f * Hvar f μ) ≤
        2 * MI Prod.fst Prod.snd (posteriorJoint μ k) + categoricalMismatch μ k := by
  let R := fun n => race (smooth k n)
  have hr (n) : IsPMF (R n) := race_pmf _
  have hm (n) : R n ∈ Set.Icc (0 : (Ω → L) → ℝ) 1 := by
    refine ⟨(hr n).nonneg,fun f => ?_⟩
    exact (single_le_sum (fun i _ => (hr n).nonneg i) (mem_univ f)).trans_eq (one (hr n))
  obtain ⟨r,hmem,u,hu,ht⟩ := isCompact_Icc.tendsto_subseq hm
  have hk' := (smooth_limit k).comp hu.tendsto_atTop
  have hn (n x) := (smooth_positive hk n x).1
  have hp (n x) := (smooth_positive hk n x).2
  refine ⟨r,⟨hmem.1,?_⟩,?_,?_⟩
  · have hc : Continuous (mass : ((Ω → L) → ℝ) → ℝ) := by unfold mass; fun_prop
    have he : mass ∘ R ∘ u = fun _ => (1:ℝ) := funext fun n => (hr _).total
    exact tendsto_nhds_unique ((hc.tendsto r).comp ht) (he.symm ▸ tendsto_const_nhds)
  · intro x
    have hh := ((continuous_push_map (fun f : Ω → L => f x)).tendsto r).comp ht
    have he : push (fun f : Ω → L => f x) ∘ R ∘ u = fun n => smooth k (u n) x :=
      funext fun n => race_draw (hn _) (hp _) x
    rw [he] at hh
    exact tendsto_nhds_unique hh (tendsto_pi_nhds.mp hk' x)
  · intro μ hμ
    rw [← penalty_eq hμ hk]
    have hc : Continuous (fun s : (Ω → L) → ℝ => ∑ f, s f * Hvar f μ) := by fun_prop
    apply le_of_tendsto_of_tendsto' ((hc.tendsto r).comp ht)
      (((continuous_penalty μ).tendsto k).comp hk')
    intro n
    change (∑ f, R (u n) f * Hvar f μ) ≤ penalty μ (smooth k (u n))
    rw [penalty_eq hμ (hn _)]
    exact race_entropy (hn _) (hp _) hμ

end
end Solution.Coupling
