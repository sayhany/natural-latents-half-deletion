import stoch_to_det.Toolkit
import Mathlib.Data.Finset.Max

/-!
# Rounding a family of probability rows with shared thresholds

Take an optimal map for a weighted sum of unary costs and disagreement
costs. Offer one label to all rows whose mass on that label exceeds
a common threshold. Averaging this comparison over thresholds and
then summing over labels bounds the optimal cost by the fractional
unary cost plus twice the mean total variation.
-/

namespace Solution.Coupling
open stoch_to_det Finset
noncomputable section

def step (t x : ℝ) : ℝ := if t ≤ x then 1 else 0

lemma lengths (F : Finset ℝ) (c : ℝ) (hc : ∀ y ∈ F, c ≤ y) :
    ∃ w : ℝ → ℝ, (∀ t ∈ F, 0 ≤ w t) ∧ ∀ y ∈ F, ∑ t ∈ F, w t * step t y = y - c := by
  induction F using Finset.induction_on_min generalizing c with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | insert a F ha ih =>
    have hn : a ∉ F := fun h => lt_irrefl _ (ha a h)
    obtain ⟨w,hw,h⟩ := ih a (fun y hy => (ha y hy).le)
    let u := fun t => if t = a then a - c else w t
    have hu (t : ℝ) (ht : t ∈ F) : u t = w t := if_neg (ha t ht).ne'
    refine ⟨u,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · simp [u,sub_nonneg.mpr (hc t (mem_insert_self ..))]
      rw [hu t ht]
      exact hw t ht
    intro y hy
    rw [sum_insert hn, show u a = a-c from if_pos rfl,
      sum_congr (s₂ := F) rfl (fun t ht => congrArg (· * step t y) (hu t ht))]
    rcases mem_insert.mp hy with rfl|hy
    · have hz : ∑ t ∈ F, w t * step t y = 0 :=
        sum_eq_zero (fun t ht => by simp [step,(ha t ht).not_ge])
      rw [hz]
      simp [step]
    rw [h y hy,step,if_pos (ha y hy).le]
    ring

lemma step_abs (F : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ y ∈ F, ∑ t ∈ F, w t * step t y = y) {x y : ℝ} (hx : x ∈ F) (hy : y ∈ F) :
    ∑ t ∈ F, w t * |step t x - step t y| = |x - y| := by
  have he {a b : ℝ} (h : b ≤ a) (t : ℝ) : step t b ≤ step t a := by
    unfold step
    split_ifs <;> linarith
  rcases le_total y x with h | h
  · simp only [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (he h _)),mul_sub,sum_sub_distrib,hw _ hx,hw _ hy]
  simp only [abs_of_nonpos (sub_nonpos.mpr h),
    abs_of_nonpos (sub_nonpos.mpr (he h _)),mul_neg,mul_sub,sum_sub_distrib,sum_neg_distrib,
    hw _ hx,hw _ hy]

variable {α β : Type} [DecidableEq β]

def diff (a b : β) : ℝ := if a = b then 0 else 1

def offer (g : α → β) (j : β) (v : α → ℝ) (t : ℝ) (a : α) :=
  if t ≤ v a then j else g a

lemma diff_update (g : α → β) (j : β) (v : α → ℝ) (t : ℝ) (a b : α) :
    diff (offer g j v t a) (offer g j v t b) - diff (g a) (g b) ≤
      |step t (v a) - step t (v b)| - step t (v a) * diff (g a) (g b) := by
  by_cases ha : t ≤ v a <;> by_cases hb : t ≤ v b <;>
    norm_num [offer,diff,step,ha,hb] <;> split_ifs <;> norm_num

variable [Fintype α]

lemma integrate_threshold (v u : α → ℝ) (hv : ∀ a, 0 ≤ v a) (J : α → α → ℝ) (g : α → β)
    (h : ∀ t, 0 ≤ (∑ a, step t (v a) * u a) +
      ∑ a, ∑ b, J a b * (|step t (v a) - step t (v b)| - step t (v a) * diff (g a) (g b))) :
    0 ≤ (∑ a, v a * u a) + ∑ a, ∑ b, J a b * (|v a - v b| - v a * diff (g a) (g b)) := by
  let F := univ.image v
  have hm (a) : v a ∈ F := mem_image_of_mem _ (mem_univ a)
  obtain ⟨w,hw,hw'⟩ := lengths F 0 (by
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact hv a)
  simp only [sub_zero] at hw'
  have hh := sum_nonneg (s := F) fun t ht => mul_nonneg (hw t ht) (h t)
  have hu (a) : ∑ t ∈ F, w t * (step t (v a) * u a) = v a * u a := by
    simp only [hw' _ (hm a),← mul_assoc,← sum_mul]
  have he (a b) :
      ∑ t ∈ F, w t * (J a b * (|step t (v a) - step t (v b)| -
        step t (v a) * diff (g a) (g b))) =
      J a b * (|v a - v b| - v a * diff (g a) (g b)) := by
    simp only [mul_left_comm (w _) (J a b),← mul_sum,mul_sub,sum_sub_distrib,
      step_abs F w hw' (hm a) (hm b),← mul_assoc (w _),← sum_mul,hw' _ (hm a)]
  simp only [mul_add,mul_sum,sum_add_distrib] at hh
  rw [sum_comm,sum_comm (s := F)] at hh
  simp_rw [hu, sum_comm (s := F),he] at hh
  exact hh

variable [Fintype β]

def objective (u : α → β → ℝ) (J : α → α → ℝ) (g : α → β) :=
  (∑ a, u a (g a)) + ∑ a, ∑ b, J a b * diff (g a) (g b)

lemma compare_offer (u : α → β → ℝ) (J : α → α → ℝ) (hJ : ∀ a b, 0 ≤ J a b)
    {g : α → β} (hg : ∀ f, objective u J g ≤ objective u J f)
    (j : β) (v : α → ℝ) (hv : ∀ a, 0 ≤ v a) :
    0 ≤ (∑ a, v a * (u a j - u a (g a))) +
      ∑ a, ∑ b, J a b * (|v a - v b| - v a * diff (g a) (g b)) := by
  apply integrate_threshold v _ hv
  intro t
  apply (sub_nonneg.mpr (hg (offer g j v t))).trans
  rw [objective,objective,add_sub_add_comm,← sum_sub_distrib,← sum_sub_distrib]
  apply add_le_add
  · apply sum_le_sum
    intro a _
    by_cases h : t ≤ v a <;> simp [offer,step,h]
  apply sum_le_sum
  intro a _
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro b _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (diff_update ..) (hJ a b)

theorem pivot [DecidableEq α] [Nonempty β] (u : α → β → ℝ) (J : α → α → ℝ)
    (hJ : ∀ a b, 0 ≤ J a b) (r : α → β → ℝ) (hr : ∀ a, IsPMF (r a)) :
    ∃ g, objective u J g ≤ (∑ a, ∑ j, r a j * u a j) +
      ∑ a, ∑ b, J a b * (2 * tvDist (r a) (r b)) := by
  obtain ⟨g,_,hg⟩ := exists_min_image univ (objective u J) univ_nonempty
  have h := sum_nonneg (s := univ) fun j _ =>
    compare_offer u J hJ (fun f => hg f (mem_univ _)) j (fun a => r a j)
      (fun a => (hr a).nonneg j)
  have ht (a) : ∑ j, r a j = 1 := (hr a).total
  have hv (a b) : ∑ j, |r a j - r b j| = 2 * tvDist (r a) (r b) := by
    unfold tvDist; ring
  have he (a) : ∑ j, ∑ b, J a b * (|r a j - r b j| - r a j * diff (g a) (g b)) =
      (∑ b, J a b * (2 * tvDist (r a) (r b))) - ∑ b, J a b * diff (g a) (g b) := by
    rw [sum_comm,← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    rw [← mul_sum,sum_sub_distrib,hv,← sum_mul,ht,one_mul,mul_sub]
  rw [sum_add_distrib,sum_comm,sum_comm (s := (univ : Finset β))] at h
  simp_rw [he] at h
  simp only [mul_sub,sum_sub_distrib,← sum_mul,ht,one_mul] at h
  refine ⟨g,?_⟩
  unfold objective
  linarith only [h]

end
end Solution.Coupling
