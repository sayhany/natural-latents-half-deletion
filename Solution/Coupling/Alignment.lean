import Solution.Coupling.Energy

/-!
# The cost of aligning two deviations with prescribed signs

For each column of signs, control its signed average under the
posterior. Large squared averages take away from the maximum possible
correlation of the deviations. The fourth order term in the entropy
estimate pays for changing the weights used to compute an average.
-/

namespace Solution.Coupling.Ordered
open stoch_to_det Finset Real
open Rounding (δ)
noncomputable section

variable {α : Type} [Fintype α] {q r : α → ℝ}

def shift (q r s : α → ℝ) := ∑ b, (q b-r b)*s b
def mean (q r s : α → ℝ) := ∑ b, center (q b) (r b) * s b

lemma shift_sq (hq : IsPMF q) (hr : IsPMF r) {s : α → ℝ} (hs : ∀ b, (s b)^2 = 1) :
    (shift q r s)^2 ≤ total q r := by
  let H := shift q r s
  have h (b) : 0 ≤ energy (q b) (r b) - 2*H*((q b-r b)*s b) +
      H^2 * center (q b) (r b) := by
    rw [energy,← center_dev (hq.nonneg b) (hr.nonneg b)]
    linarith only [mul_nonneg (center_nn (hq.nonneg b) (hr.nonneg b))
      (sq_nonneg (dev (q b) (r b) - H*s b)),congrArg (H^2 * center (q b) (r b) * ·) (hs b)]
  have ht := sum_nonneg (s := univ) fun b _ => h b
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,center_sum hq hr] at ht
  unfold H shift at ht
  unfold total shift
  linarith only [ht]

lemma mean_sq (hq : IsPMF q) (hr : IsPMF r) {s : α → ℝ} (hs : ∀ b, (s b)^2 = 1) (z : ℝ) :
    z^2 * (mean q r s)^2 ≤ total q r + z^2 - 2*z*shift q r s := by
  let m := mean q r s
  have h (b) : 0 ≤ energy (q b) (r b) - 2*z*((q b-r b)*s b) + 2*z*m*(q b-r b) +
      (z^2+z^2*m^2) * center (q b) (r b) - 2*z^2*m*(center (q b) (r b) * s b) := by
    rw [energy,← center_dev (hq.nonneg b) (hr.nonneg b)]
    linarith only [mul_nonneg (center_nn (hq.nonneg b) (hr.nonneg b))
      (sq_nonneg (dev (q b) (r b) - z*(s b-m))),congrArg (z^2 * center (q b) (r b) * ·) (hs b)]
  have ht := sum_nonneg (s := univ) fun b _ => h b
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,center_sum hq hr,
    Rounding.one hq,Rounding.one hr] at ht
  unfold m mean at ht
  unfold total mean shift
  linarith only [ht]

lemma mix (m H z : ℝ) :
    49*z^2*(m+2*H/3)^2 ≤ 250*z^2*m^2 + 1951/72*z^2*H^2 := by
  linarith only [sq_nonneg (z*(201*m-98*H/3)),sq_nonneg (z*H)]

lemma one_column (hq : IsPMF q) (hr : IsPMF r) {s : α → ℝ}
    (hs : ∀ b, (s b)^2 = 1) (c : α) :
    49*(energy (q c) (r c)*(∑ b, q b*s b)^2) + 500*((q c-r c)*shift q r s) ≤
    250*total q r*center (q c) (r c) + (250+1951/72*total q r)*energy (q c) (r c) := by
  have he : (∑ b, q b*s b) = mean q r s + 2*shift q r s/3 := by
    rw [mean,shift,mul_sum,sum_div,← sum_add_distrib]
    exact sum_congr rfl fun b _ => by unfold center; ring
  let z := dev (q c) (r c)
  have hm := mix (mean q r s) (shift q r s) z
  rw [← he] at hm
  have ht : 49*z^2*(∑ b, q b*s b)^2 + 500*z*shift q r s ≤
      250*total q r + (250+1951/72*total q r)*z^2 := by
    linarith only [hm,mean_sq hq hr hs z,
      mul_le_mul_of_nonneg_left (shift_sq hq hr hs) (sq_nonneg z)]
  rw [← center_dev (hq.nonneg c) (hr.nonneg c),energy]
  unfold z at ht
  linarith only [mul_le_mul_of_nonneg_left ht (center_nn (hq.nonneg c) (hr.nonneg c))]

def pairSum (q r : α → ℝ) (s : α → α → ℝ) :=
  ∑ b, ∑ c, (q b-r b)*(q c-r c)*s b c

def rankCost (q r : α → ℝ) (s : α → α → ℝ) :=
  ∑ c, energy (q c) (r c)*(∑ b, q b*s b c)^2

lemma align (hq : IsPMF q) (hr : IsPMF r) (hac : AbsCont q r)
    {s : α → α → ℝ} (hs : ∀ b c, (s b c)^2 = 1) :
    49 * rankCost q r s + 500 * pairSum q r s ≤
    49/4 * total q r + 975.5 * ∑ i, δ (q i) (r i) := by
  have ht := sum_le_sum (s := univ) fun c _ =>
    one_column hq hr (s := fun b => s b c) (fun b => hs b c) c
  have he : (∑ c, (q c-r c)*shift q r (fun b => s b c)) = pairSum q r s := by
    simp only [pairSum,shift,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  simp only [sum_add_distrib,← mul_sum,he,center_sum hq hr] at ht
  change 49*rankCost q r s + 500*pairSum q r s ≤
    250*total q r*1 + (250+1951/72*total q r)*total q r at ht
  linarith only [ht,total_le hq hr hac]

end
end Solution.Coupling.Ordered
