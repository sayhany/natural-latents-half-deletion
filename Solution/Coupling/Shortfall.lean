import Solution.Coupling.Directed
import Solution.Coupling.Covariance

/-!
# Mean loss from capping a posterior row

For a pair of rows cap the first at the second. Measure the
directed relative entropy of this subprobability to the second row.
Its mean on an edge is at most the replica defect in natural units.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset Real
open Rounding (δ)
noncomputable section

variable {α : Type} [Fintype α]

lemma pair_toll {w : α → ℝ} (hw : IsPMF w) (v : α → ℝ) (hv : ∀ a, 0 ≤ v a)
    {z : ℝ} (hz : 0 ≤ z) (hs : ∀ a, w a ≠ 0 → v a = 0 → z = 0) :
    (∑ a, ∑ b, w a * w b * toll (v a) (v b)) ≤ ∑ a, w a * δ z (v a) := by
  let f (a) := w a * offset z (v a)
  let d (a b) := w a * w b * toll (v a) (v b)
  let l (a) := w a * δ z (v a)
  have h (a b) : d a b + d b a + z * f a * f b ≤ l a * w b + w a * l b := by
    unfold f l d
    by_cases ha : w a = 0
    · simp [ha]
    by_cases hb : w b = 0
    · simp [hb]
    have hn := mul_nonneg (hw.nonneg a) (hw.nonneg b)
    rcases le_total (v a) (v b) with e|e
    · linarith only [mul_le_mul_of_nonneg_left
        (directed (hv a) (hv b) hz (hs a ha) (hs b hb) e) hn]
    linarith only [mul_le_mul_of_nonneg_left
      (directed (hv b) (hv a) hz (hs b hb) (hs a ha) e) hn]
  have ht := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ => h a b
  simp only [sum_add_distrib,← sum_mul,← mul_sum,one hw,mul_one,one_mul] at ht
  rw [sum_comm (f := fun a b => d b a)] at ht
  change (∑ a, ∑ b, d a b) ≤ ∑ a, l a
  linarith only [ht,mul_nonneg hz (sq_nonneg (∑ a, f a))]

def shortfall (u v : α → ℝ) := ∑ i, toll (u i) (v i)

lemma sum_distance {u v : α → ℝ} (hu : IsPMF u) (hv : IsPMF v) (hs : AbsCont u v) :
    (∑ i, δ (u i) (v i)) = log 2 * KL u v := by
  rw [Rounding.sum_δ hu hv,Rounding.divg,KL,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : u i = 0
  · simp [h]
  rw [lg_eq_log_div,log_div h (mt (hs _) h)]
  have := log_pos one_lt_two
  field_simp

lemma mean_shortfall {w : α → ℝ} (hw : IsPMF w) (r : α → α → ℝ)
    (hr : ∀ a, IsPMF (r a)) (hs : ∀ a, w a ≠ 0 → AbsCont w (r a)) :
    (∑ a, ∑ b, w a * w b * shortfall (r a) (r b)) ≤
      ∑ a, w a * (log 2 * KL w (r a)) := by
  have ht := sum_le_sum (s := univ) fun i _ => pair_toll hw (fun a => r a i)
    (fun a => (hr a).nonneg i) (hw.nonneg i) (fun a ha => hs a ha i)
  rw [sum_comm,sum_comm (f := fun i a => w a * δ (w i) (r a i))] at ht
  simp_rw [sum_comm (f := fun i b => w _ * w b * toll _ (r b i))] at ht
  simp only [← mul_sum] at ht
  apply ht.trans
  apply sum_le_sum
  intro a _
  by_cases ha : w a = 0
  · simp [ha]
  exact le_of_eq (congrArg (w a * ·) (sum_distance hw (hr a) (hs a ha)))

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {p : Ω → ℝ} (V : NLatent p)

theorem adjacent_cost :
    (∑ a, ∑ b, edge V a b * shortfall (row V a) (row V b)) ≤
      log 2 * V.replicaDefect := by
  have h (x : Ω) :
      p x * (∑ a, ∑ b, draw V x a * draw V x b * shortfall (row V a) (row V b)) ≤
      p x * (∑ a, draw V x a * (log 2 * KL (draw V x) (row V a))) := by
    by_cases hx : p x = 0
    · simp [hx]
    apply mul_le_mul_of_nonneg_left _ (V.base_isPMF.nonneg _)
    apply mean_shortfall (draw_pmf V x) _ (row_pmf V)
    exact fun a ha => row_support V (by rw [joint_draw]; exact mul_ne_zero hx ha)
  have ht := sum_le_sum (s := univ) fun x _ => h x
  simp only [mul_sum] at ht
  rw [sum_comm,sum_comm (f := fun x a => p x * (draw V x a * _))] at ht
  simp_rw [sum_comm (f := fun x b => p x * (draw V x _ * draw V x b * _))] at ht
  rw [defect_kl]
  simp only [edge_eq,sum_mul,joint_draw,mul_sum]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using ht

end
end Solution.Coupling
