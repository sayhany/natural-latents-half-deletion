import Solution.Arms.Interval

/-!
# Lower bounds for four tangents

Multiplying a tangent estimate by the positive first probability
u gives a cubic. Its chord lies below it on the relevant interval,
so two rational endpoint checks suffice for each tangent.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

def surface (r c u : ℝ) := 0.247975*(1-u)*(u-base)
  - r/2 * u * (margin u * (1-margin u)) - c*u

def validTangent (m : ℕ) (r c : ℝ) : Prop := 0 ≤ r ∧ r ≤ 0.47 ∧
  0 ≤ surface r c 0.38 ∧ 0 ≤ surface r c (splitLimit m)

lemma first_tangent (m : ℕ) : validTangent m 0.47 (if m = 3 then 0.04557 else 0.04772) := by
  by_cases h : m = 3 <;> norm_num [validTangent,surface,margin,base,retain,splitLimit,h]
lemma middle_tangent (m : ℕ) : validTangent m 0.295 (if m = 3 then 0.0604 else 0.06444) := by
  by_cases h : m = 3 <;> norm_num [validTangent,surface,margin,base,retain,splitLimit,h]
lemma last_tangent (m : ℕ) : validTangent m 0.18 (if m = 3 then 0.07014 else 0.07507) := by
  by_cases h : m = 3 <;> norm_num [validTangent,surface,margin,base,retain,splitLimit,h]

lemma final_tangent (m : ℕ) : validTangent m 0.14 (if m = 3 then 0.07353 else 0.07877) := by
  by_cases h : m = 3 <;> norm_num [validTangent,surface,margin,base,retain,splitLimit,h]

lemma surface_bound {m : ℕ} {r c u : ℝ} (h : validTangent m r c) (hl : 0.38 ≤ u)
    (hr : u ≤ splitLimit m) :
    0 ≤ surface r c u := by
  have hM := split_bounds m
  let k := 0.247975-r*(0.020475+0.1035125*(u+0.38+splitLimit m))
  have hk : 0 ≤ k := by
    unfold k
    linarith only [mul_le_mul h.2.1 (show 0.020475+0.1035125*(u+0.38+splitLimit m) ≤ 0.18 by linarith)
      (by linarith : 0 ≤ 0.020475+0.1035125*(u+0.38+splitLimit m)) (by norm_num)]
  have he : (splitLimit m-0.38)*surface r c u =
      (splitLimit m-u)*surface r c 0.38 + (u-0.38)*surface r c (splitLimit m) +
       (splitLimit m-0.38)*(u-0.38)*(splitLimit m-u)*k := by
    unfold k surface margin retain
    ring
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hr
  have hp : 0 < splitLimit m - 0.38 := by unfold splitLimit; split <;> norm_num
  apply nonneg_of_mul_nonneg_right _ hp
  linarith only [he,mul_nonneg hb h.2.2.1,mul_nonneg ha h.2.2.2,
    mul_nonneg hp.le (mul_nonneg (mul_nonneg ha hb) hk)]

lemma tangent_value {m : ℕ} {r c u v : ℝ} (h : validTangent m r c) (he : u*v = base)
    (hl : 0.38 ≤ u) (hr : u ≤ splitLimit m) :
    c ≤ gain u v - r/2 * (margin u * (1-margin u)) := by
  have hs := surface_bound h hl hr
  apply le_of_mul_le_mul_left _ (by linarith only [hl] : 0 < u)
  unfold surface at hs
  unfold gain jointHit retain
  linarith only [hs,he,congrArg (fun x => u*x) he]

end
end Solution.Arms
