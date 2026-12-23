import Solution.Rounding.Divergence

/-!
# Squared imbalance at the rank of a weighted atom

Break ties both ways. On a lower set, the average of the squared
imbalances is at least one quarter even after weighting the atoms
by a decreasing nonnegative function. The polynomial below measures
the excess for a prefix. It is nonnegative at every prefix mass.
-/

namespace Solution.Coupling.Ordered
open stoch_to_det Finset Real
open Rounding (δ)
noncomputable section

def primitive (p : ℝ) := p * (4*p-3)^2
def bracket (x y : ℝ) := 6*(x^2+y^2)-3

lemma prefix_step {l u : ℝ} (h : l ≤ u) :
    primitive u - primitive l ≤ (u-l)*bracket (1-2*l) (1-2*u) := by
  unfold primitive bracket
  linarith only [pow_nonneg (sub_nonneg.mpr h) 3]

def flag (x y : ℝ) : ℝ := if x ≤ y then 1 else -1

variable {α : Type} [Fintype α] (q v : α → ℝ)

def below (t : ℝ) := ∑ b, q b * flag t (v b)
def above (t : ℝ) := ∑ b, q b * (-flag (v b) t)
def balance (t : ℝ) := bracket (below q v t) (above q v t)

lemma below_eq (hq : IsPMF q) (t : ℝ) :
    below q v t = 1 - 2*(∑ b ∈ univ.filter (fun b => v b < t), q b) := by
  have h (b) : q b * flag t (v b) = q b - 2*(if v b < t then q b else 0) := by
    unfold flag
    split <;> rename_i he
    · rw [if_neg he.not_gt]; ring
    rw [if_pos (lt_of_not_ge he)]; ring
  simp only [below,h,sum_sub_distrib,← mul_sum,Rounding.one hq,sum_filter]

lemma above_eq (hq : IsPMF q) (t : ℝ) :
    above q v t = 1 - 2*(∑ b ∈ univ.filter (fun b => v b ≤ t), q b) := by
  have h (b) : q b * (-flag (v b) t) = q b - 2*(if v b ≤ t then q b else 0) := by
    unfold flag
    split <;> ring
  simp only [above,h,sum_sub_distrib,← mul_sum,Rounding.one hq,sum_filter]

lemma lower_set (hq : IsPMF q) (f : α → ℝ) (S : Finset α)
    (hs : ∀ i ∈ S, ∀ j, v j ≤ v i → j ∈ S)
    (hf : ∀ i ∈ S, ∀ j ∈ S, v i ≤ v j → f j ≤ f i)
    (k : ℝ) (hk : 0 ≤ k) (hl : ∀ i ∈ S, k ≤ f i) :
    k * primitive (∑ i ∈ S, q i) ≤ ∑ i ∈ S, q i * f i * balance q v (v i) := by
  classical
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e,primitive]
    obtain ⟨a,ha,hmax⟩ := S.exists_max_image v ne
    let T := univ.filter fun i => v i < v a
    have ht (i) : i ∈ T ↔ v i < v a := by simp [T]
    have hT : T ⊂ S := by
      refine ⟨fun i hi => hs a ha i ((ht i).mp hi).le,?_⟩
      exact fun h => lt_irrefl _ ((ht a).mp (h ha))
    have h₀ : ∀ i ∈ T, ∀ j, v j ≤ v i → j ∈ T := fun i hi j he =>
      (ht j).mpr (he.trans_lt ((ht i).mp hi))
    have h₁ := ih T hT h₀ (fun i hi j hj => hf i (hT.1 hi) j (hT.1 hj)) (f a)
      (hk.trans (hl a ha)) (fun i hi => hf i (hT.1 hi) a ha (hmax i (hT.1 hi)))
    have hu : univ.filter (fun i => v i ≤ v a) = S := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨hs a ha i,hmax i⟩
    have h₂ : ∑ i ∈ S \ T, q i * f i * balance q v (v i) =
        ((∑ i ∈ S, q i) - (∑ i ∈ T, q i))*f a*balance q v (v a) := by
      rw [← sum_sdiff_eq_sub hT.1,sum_mul,sum_mul]
      apply sum_congr rfl
      intro i hi
      obtain ⟨hS,hn⟩ := mem_sdiff.mp hi
      have he := (hmax i hS).antisymm (le_of_not_gt (mt (ht i).mpr hn))
      rw [he,(hf i hS a ha he.le).antisymm (hf a ha i hS he.ge)]
    have hn := sum_nonneg (s := S) fun i _ => hq.nonneg i
    have hm := sum_le_sum_of_subset_of_nonneg hT.1 (fun i _ _ => hq.nonneg i)
    have hh := prefix_step hm
    have hb : balance q v (v a) = bracket (1-2*(∑ i ∈ T, q i)) (1-2*(∑ i ∈ S, q i)) := by
      rw [balance,below_eq q v hq,above_eq q v hq,hu]
    rw [← hb] at hh
    have h₃ := mul_le_mul_of_nonneg_left hh (hk.trans (hl a ha))
    have h₄ := mul_le_mul_of_nonneg_right (hl a ha)
      (show 0 ≤ primitive (∑ i ∈ S, q i) from mul_nonneg hn (sq_nonneg _))
    apply h₄.trans
    conv_rhs => rw [← sum_sdiff hT.1, h₂]
    linarith only [h₁,h₃]

lemma reverse_balance (t : ℝ) : balance q (fun i => -v i) (-t) = balance q v t := by
  simp only [balance,bracket,below,above,flag,neg_le_neg_iff,mul_neg,sum_neg_distrib,neg_sq]
  ring

end
end Solution.Coupling.Ordered
