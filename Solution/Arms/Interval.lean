import Solution.Arms.Mass

/-!
# Prices for the two pieces of an active arm

For silence probabilities u,v in the original product the
probabilities of the patterns 11, 10 and 01 in the tilted law are
jointHit u v, edgeCap v and edgeCap u. The two product silence
probabilities multiply to base. We put the smaller piece first.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

def jointHit (u v : ℝ) := retain*(1-u)*(1-v)/2
def gain (u v : ℝ) := (1-retain/2) * jointHit u v
def margin (u : ℝ) := retain*(1-u)/2
def edgeCap (u : ℝ) := retain*(u-base)/2

lemma margin_bound {u : ℝ} (hu : 0 ≤ u) : margin u ≤ 1/2 := by
  unfold margin retain
  linarith only [hu]

lemma edge_eq (u : ℝ) : (1 + blank u)/2 = edgeCap u + (q+a) := by
  unfold blank edgeCap q a retain base
  ring

lemma mass_id {u v : ℝ} (he : u*v = base) :
    jointHit u v + edgeCap v + edgeCap u = a := by
  unfold jointHit edgeCap a retain base
  unfold base at he
  linarith only [he]

lemma margin_id {u v : ℝ} (he : u*v = base) : jointHit u v + edgeCap v = margin u := by
  unfold jointHit edgeCap margin retain
  linarith only [he]

lemma edge_product {u v : ℝ} (he : u*v = base) :
    jointHit u v*(retain*base/2) = edgeCap v * edgeCap u := by
  unfold jointHit edgeCap
  rw [← he]
  ring

lemma gain_id {u v : ℝ} (he : u*v = base) :
    gain u v = jointHit u v * (a+q) - edgeCap v * edgeCap u := by
  rw [gain,← edge_product he]
  unfold a q retain base
  ring

lemma joint_upper {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u*v = base) :
    jointHit u v ≤ 0.175 := by
  have h : 0.76 ≤ u+v := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold base at he
    nlinarith only [sq_nonneg (u-v),he]
  unfold jointHit retain
  unfold base at he
  linarith only [h,he]

def splitLimit (m : ℕ) : ℝ := if m = 3 then 0.525 else 0.462

def target (m : ℕ) (u : ℝ) := if m ≤ 3 then 0.63265 else 0.645-0.015*u

def outer (m : ℕ) (x : ℝ) := if m = 3 then 0.0544 - 0.916*x else 0.0572 - 0.75*x

def jointFloor (m : ℕ) : ℝ := if m = 3 then 0.15668 else 0.16827

lemma split_bounds (m : ℕ) : 0.38 ≤ splitLimit m ∧ splitLimit m ≤ 0.525 := by
  unfold splitLimit
  split <;> norm_num

lemma gain_interval {m : ℕ} {t u v : ℝ} (hp : 0 < t) (hs : t ≤ 1) (ht : t^m = base)
    (hm : 2 ≤ m) (hc : u = t^(m/2)) (hv : v ≤ u) (he : u*v = base) :
    0.38 ≤ u ∧ u ≤ splitLimit m := by
  have hu : 0 ≤ u := hc.symm ▸ pow_nonneg hp.le _
  constructor
  · apply le_of_sq_le_sq _ hu
    unfold base at he
    nlinarith only [he,mul_le_mul_of_nonneg_left hv hu]
  unfold splitLimit
  split
  · rename_i h
    subst m
    norm_num at hc
    by_contra! hn
    rw [hc] at hn
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.525) hn.le 3
    rw [ht] at hh
    norm_num [base] at hh
  rename_i h
  have hf : u^5 ≤ base^2 := by
    rw [hc,← pow_mul,← ht,← pow_mul]
    exact pow_le_pow_of_le_one hp.le hs (by omega)
  by_contra! hn
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.462) hn.le 5
  unfold base at hf
  linarith only [hh,hf]

lemma joint_floor {m : ℕ} {u v : ℝ} (hl : 0.38 ≤ u) (hr : u ≤ splitLimit m)
    (he : u*v = base) : jointFloor m ≤ jointHit u v := by
  apply le_of_mul_le_mul_left _ (by linarith only [hl] : 0 < u)
  unfold jointHit retain jointFloor
  unfold splitLimit at hr
  unfold base at he
  split_ifs at hr ⊢ <;>
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr),hl,hr,he,
      congrArg (fun x => u*x) he]

lemma mass_variance {x y M p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : x+y = M) (ht : M ≤ 1) (h : x ≤ p) (hp : p ≤ 1/2) :
    M*x*y ≤ p*(1-p) := by
  calc
    M*x*y ≤ x*y := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hx ht) hy
    _ ≤ x*(1-x) := mul_le_mul_of_nonneg_left (by linarith) hx
    _ ≤ p*(1-p) := by linarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 1-x-p)]

lemma determinant {j x y w z u v : ℝ} (hj : 0 ≤ j) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (ha : z ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u*v = base)
    (hr : a-z ≤ j+x+y) (hw : a+q-z ≤ w)
    (h₁ : x ≤ edgeCap v) (h₂ : y ≤ edgeCap u) :
    gain u v - 0.786*z + z^2 ≤ j*w-x*y := by
  have hw' : jointHit u v - z ≤ j := by linarith only [hr,h₁,h₂,mass_id he]
  have hm : 0 ≤ a+q-z := by linarith only [ha,positive]
  have hxy := mul_le_mul h₁ h₂ hy (hx.trans h₁)
  have h₀ := mul_le_mul hw' hw hm hj
  have hs : jointHit u v + (a+q) ≤ 0.786 := by
    unfold a q
    linarith only [joint_upper hu hv he]
  rw [gain_id he]
  linarith only [h₀,hxy,mul_le_mul_of_nonneg_right hs hz]

end
end Solution.Arms
