import Solution.Rounding.Trim

/-!
# Keeping a large submatrix with controlled marginals

Remove the entries where the component density exceeds K times the
mixture density. Also trim rows and columns, choosing a rectangle that
maximizes four times the remaining mass less the two original marginal
masses. Each surviving row and column retains at least a quarter of its
mass, while the total loss is at most twice the initial loss.
-/

namespace Solution.Rounding
open stoch_to_det Finset Real
noncomputable section

section Matrix

variable {ι Ω : Type} [Fintype ι] [Fintype Ω] [DecidableEq ι] [DecidableEq Ω]

def block (M : ι → Ω → ℝ) (S : Finset ι) (T : Finset Ω) := ∑ i ∈ S, ∑ x ∈ T, M i x

lemma rectangle {w : ι → ℝ} {p : Ω → ℝ} (hw : IsPMF w) (hp : IsPMF p)
    (M : ι → Ω → ℝ) (hm : ∀ i x, 0 ≤ M i x)
    (hr : ∀ i, ∑ x, M i x ≤ w i) (hc : ∀ x, ∑ i, M i x ≤ p x) :
    ∃ S T, 1 - block M S T ≤ 2 * (1 - block M univ univ) ∧
      (∀ i ∈ S, w i ≤ 4 * ∑ x ∈ T, M i x) ∧
      (∀ x ∈ T, p x ≤ 4 * ∑ i ∈ S, M i x) := by
  let F := fun z : Finset ι × Finset Ω =>
    4 * block M z.1 z.2 - prob w z.1 - prob p z.2
  obtain ⟨⟨S,T⟩, _, h⟩ := exists_max_image univ F univ_nonempty
  have h₀ (s : Finset ι) (t : Finset Ω) :
      4 * block M s t - prob w s - prob p t ≤ 4 * block M S T - prob w S - prob p T :=
    h (s,t) (mem_univ _)
  refine ⟨S, T, ?_, ?_, ?_⟩
  · have ha : block M S T ≤ prob w S :=
      sum_le_sum fun i _ => (sum_le_sum_of_subset_of_nonneg (subset_univ T)
        (fun x _ _ => hm i x)).trans (hr i)
    have hb : block M S T ≤ prob p T := by
      rw [block, sum_comm]
      exact sum_le_sum fun x _ => (sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun i _ _ => hm i x)).trans (hc x)
    have he := h₀ univ univ
    rw [prob, prob, one hw, one hp] at he
    linarith only [he, ha, hb]
  · intro i hi
    have he := h₀ (S.erase i) T
    simp only [block, prob] at he
    linarith only [he, sum_erase_add S (fun j => ∑ x ∈ T, M j x) hi, sum_erase_add S w hi]
  · intro x hx
    have he := h₀ S (T.erase x)
    simp only [block, prob] at he
    rw [sum_comm (s := S) (t := T.erase x), sum_comm (s := S) (t := T)] at he
    linarith only [he, sum_erase_add T (fun y => ∑ i ∈ S, M i y) hx, sum_erase_add T p hx]

end Matrix

variable {Ω : Type} [Fintype Ω] {p q r : Ω → ℝ}
variable [DecidableEq Ω]

def light (V : NLatent p) (K : ℝ) (v : V.ι) :=
  univ.filter fun x => V.comp v x ≤ K * p x

def regular (V : NLatent p) (G : V.ι → Finset Ω) (K : ℝ) : Prop :=
  ∀ v, V.prior v ≠ 0 → ∀ x ∈ G v, V.comp v x ≤ K * p x ∧
    1 / 4 ≤ prob (V.comp v) (G v) ∧ p x ≤ 4 * kept V G x

lemma prune (V : NLatent p) (K : ℝ) :
    ∃ G, discarded V G ≤ 2 * discarded V (light V K) ∧ regular V G K := by
  let M := fun v x => V.prior v * (if x ∈ light V K v then V.comp v x else 0)
  have hm (v : V.ι) (x : Ω) : 0 ≤ M v x := by
    unfold M
    refine mul_nonneg (V.prior_isPMF.nonneg _) ?_
    split
    · exact (V.comp_isPMF _).nonneg _
    · exact le_rfl
  have hr (v : V.ι) : ∑ x, M v x ≤ V.prior v := by
    have hh := mul_le_mul_of_nonneg_left (prob_le (V.comp_isPMF v) (light V K v))
      (V.prior_isPMF.nonneg v)
    simpa [M, ← mul_sum, ← sum_filter, prob] using hh
  obtain ⟨S, T, hl, hs, ht⟩ := rectangle V.prior_isPMF (mixture_pmf V) M hm hr
    (fun x => kept_le V (light V K) x)
  let G := fun v => if v ∈ S then T ∩ light V K v else ∅
  have row (v : V.ι) (hv : v ∈ S) : ∑ x ∈ T, M v x = V.prior v * prob (V.comp v) (G v) := by
    simp [M, G, hv, prob, ← mul_sum]
  have col (x : Ω) (hx : x ∈ T) : ∑ i ∈ S, M i x = kept V G x := by
    rw [kept, ← sum_filter_of_ne (s := univ) (p := fun i => i ∈ S)]
    · rw [filter_mem_eq_inter, univ_inter]
      apply sum_congr rfl
      intro i hi
      simp [G, hi, hx, M]
    · intro i _ hi
      by_contra hn
      simp [G, hn] at hi
  refine ⟨G, ?_, ?_⟩
  · have ha : block M S T = retained V G := by
      rw [block, retained, ← sum_filter_of_ne (s := univ) (p := fun i => i ∈ S)]
      · rw [filter_mem_eq_inter, univ_inter]
        exact sum_congr rfl row
      · intro i _ hi
        by_contra hn
        simp [G, hn, prob] at hi
    have hb : block M univ univ = retained V (light V K) := by
      simp [block, M, retained, prob, ← mul_sum]
    linarith only [ha, hb, hl, retained_add V G, retained_add V (light V K)]
  · intro v hv x hx
    have hvS : v ∈ S := by by_contra hn; simp [G, hn] at hx
    simp only [G, if_pos hvS, mem_inter] at hx
    refine ⟨(mem_filter.mp hx.2).2, ?_, (ht x hx.1).trans_eq (by rw [col x hx.1])⟩
    have he := hs v hvS
    rw [row v hvS] at he
    apply le_of_mul_le_mul_left _ ((V.prior_isPMF.nonneg v).lt_of_ne (Ne.symm hv))
    linarith only [he]

lemma regular_bound (V : NLatent p) {G : V.ι → Finset Ω} {K : ℝ} (hK : 0 ≤ K)
    (h : regular V G K) (hc : 0 < retained V G) :
    ∀ v, (cut V G hc).prior v ≠ 0 → ∀ x,
      (cut V G hc).comp v x ≤ 4 * K * p x ∧ (cut V G hc).comp v x ≤ 16 * K * trimmed V G x := by
  change ∀ v, cutPrior V G v ≠ 0 → ∀ x, given (V.comp v) (G v) x ≤ _ ∧
    given (V.comp v) (G v) x ≤ _
  intro v hv x
  have hv' : V.prior v ≠ 0 := by intro ht; simp [cutPrior, ht] at hv
  have hs : prob (V.comp v) (G v) ≠ 0 := by intro ht; simp [cutPrior, ht] at hv
  have hx₁ := (mixture_pmf V).nonneg x
  have hx₀ := (trim_pmf V G hc).nonneg x
  rw [given, if_neg hs]
  split
  · rename_i hx
    obtain ⟨h₁, h₂, h₃⟩ := h v hv' x hx
    have hm : kept V G x ≤ trimmed V G x := by
      rw [← trim_mul V G hc]
      exact mul_le_of_le_one_left hx₀ (by linarith [retained_add V G, discarded_nn V G])
    constructor
    · rw [div_le_iff₀ (by linarith : 0 < prob (V.comp v) (G v))]
      linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (mul_nonneg hK hx₁)]
    rw [div_le_iff₀ (by linarith : 0 < prob (V.comp v) (G v))]
    linarith only [h₁, mul_le_mul_of_nonneg_left h₃ hK, mul_le_mul_of_nonneg_left hm hK,
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg hK hx₀)]
  · constructor <;> positivity

end
end Solution.Rounding
