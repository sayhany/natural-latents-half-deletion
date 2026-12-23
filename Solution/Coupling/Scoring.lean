import Solution.Products
import stoch_to_det.NVarAlphabetFree

/-!
# Conditional entropy as logarithmic prediction loss

Scoring the true conditional law gives equality. Scoring any other
conditional distribution with the required support gives an upper
bound. We express the condition on the true law by multiplication, so
that zero-mass contexts can have any distribution.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset
noncomputable section

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] {p : Ω → ℝ}

omit [DecidableEq α] in
lemma one {q : α → ℝ} (hq : IsPMF q) : ∑ a, q a = 1 := hq.total

omit [Fintype α] in
lemma push_pos (hp : IsPMF p) (f : Ω → α) {x : Ω} (hx : p x ≠ 0) :
    0 < push f p (f x) := by
  apply lt_of_lt_of_le (lt_of_le_of_ne (hp.nonneg x) (Ne.symm hx))
  exact single_le_sum (fun i _ => hp.nonneg i) (mem_filter.mpr ⟨mem_univ x,rfl⟩)

lemma score_eq (hp : IsPMF p) (f : Ω → α) :
    Hvar f p = -(∑ x, p x * lg (push f p (f x))) := by
  rw [Hvar,Signals.H_neg (isPMF_push hp)]
  exact congrArg Neg.neg (sum_push_mul f p (fun y => lg (push f p y)))

def predicts (p : Ω → ℝ) (Y : Ω → α) (Z : Ω → β) (r : β → α → ℝ) : Prop :=
  ∀ y z, push (fun i => (Y i,Z i)) p (y,z) = push Z p z * r z y

lemma predicts.support (hp : IsPMF p) {Y : Ω → α} {Z : Ω → β} {r : β → α → ℝ}
    (h : predicts p Y Z r) {i : Ω} (hi : p i ≠ 0) : r (Z i) (Y i) ≠ 0 := by
  intro he
  have ht := push_pos hp (fun j => (Y j,Z j)) hi
  rw [h,he,mul_zero] at ht
  exact lt_irrefl _ ht

omit [Fintype α] [DecidableEq α] in
lemma log_joint (hp : IsPMF p) (Y : Ω → α) (Z : Ω → β) (r : β → α → ℝ)
    (hs : ∀ i, p i ≠ 0 → r (Z i) (Y i) ≠ 0) :
    -(∑ i, p i * lg (push Z p (Z i) * r (Z i) (Y i))) =
      Hvar Z p - ∑ i, p i * lg (r (Z i) (Y i)) := by
  rw [score_eq hp]
  have he (i) : p i * lg (push Z p (Z i) * r (Z i) (Y i)) =
      p i * lg (push Z p (Z i)) + p i * lg (r (Z i) (Y i)) := by
    by_cases hi : p i = 0
    · simp [hi]
    simp only [lg_eq_log_div, Real.log_mul (push_pos hp Z hi).ne' (hs i hi),add_div,mul_add]
  simp only [he,sum_add_distrib]
  ring

lemma predicts.cond (hp : IsPMF p) {Y : Ω → α} {Z : Ω → β} {r : β → α → ℝ}
    (h : predicts p Y Z r) : condH Y Z p = -(∑ i, p i * lg (r (Z i) (Y i))) := by
  rw [condH,score_eq hp]
  unfold predicts at h
  simp_rw [h]
  rw [log_joint hp Y Z r (fun _ => predicts.support hp (r := r) (Y := Y) (Z := Z) h)]
  ring

lemma upper_score (hp : IsPMF p) (Y : Ω → α) (Z : Ω → β) (r : β → α → ℝ)
    (hr : ∀ z, IsPMF (r z)) (hs : ∀ i, p i ≠ 0 → r (Z i) (Y i) ≠ 0) :
    condH Y Z p ≤ -(∑ i, p i * lg (r (Z i) (Y i))) := by
  let f := fun i => (Y i,Z i)
  let q := fun w : α × β => push Z p w.2 * r w.2 w.1
  have hz : IsPMF (push Z p) := isPMF_push hp
  have hq : IsPMF q := by
    refine ⟨fun w => mul_nonneg (hz.nonneg _) ((hr w.2).nonneg _),?_⟩
    rw [mass,Fintype.sum_prod_type,sum_comm]
    simp only [q,← mul_sum,fun z => one (hr z),mul_one,one hz]
  have hac : AbsCont (push f p) q := by
    intro w hw
    apply sum_eq_zero
    intro i hi
    obtain rfl := (mem_filter.mp hi).2
    by_contra hi'
    exact mul_ne_zero (push_pos hp Z hi').ne' (hs i hi') hw
  have hf : IsPMF (push f p) := isPMF_push hp
  have hk : 0 ≤ KL (push f p) q := le_trans (by positivity) (pinsker hf hq hac)
  rw [Signals.KL_eq hf hac,sum_push_mul f p (fun w => lg (q w))] at hk
  change 0 ≤ -(∑ i, p i * lg (push Z p (Z i) * r (Z i) (Y i))) - Hvar f p at hk
  rw [log_joint hp Y Z r hs] at hk
  change Hvar f p - Hvar Z p ≤ _
  linarith only [hk]

end
end Solution.Coupling
