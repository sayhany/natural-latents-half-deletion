import Solution.Spectrum.Geometry

/-!
# Polynomial estimates for a fractional power

On [0,8] the quadratic Taylor polynomial with enlarged quadratic
coefficient bounds the power 23/9. Substitute the ninth root and
factor out the double zero at one. The remaining polynomial is a
sum of nonnegative terms up to 63/50. Beyond eight a linear function
suffices to bound the power 5/9.
-/

namespace Solution.Spectrum
open stoch_to_det Finset Real Rounding
noncomputable section

set_option maxHeartbeats 900000 in
lemma polynomial {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 63/50) :
    x^23 ≤ 1 + 23/9*(x^9-1) + 19/5*(x^9-1)^2 := by
  have h := sub_nonneg.mpr hu
  have he : 0 ≤ (x-1)^2 * ((63-50*x) *
      (80 + 223*x + 417*x^2 + 651*x^3 + 917*x^4 + 1208*x^5 + 1519*x^6 +
      1846*x^7 + 2186*x^8 + 2356*x^9 + 2391*x^10 + 2319*x^11 + 2161*x^12 + 1936*x^13 +
      1657*x^14 + 1336*x^15 + 981*x^16 + 600*x^17 + 333*x^18 + 157*x^19 + 53*x^20) +
      (10 + 51*x + 29*x^2 + 37*x^3 + 29*x^4 + 46*x^5 + 53*x^6 +
      52*x^7 + 32*x^8 + 22*x^9 + 17*x^10 + 3*x^11 + 57*x^12 + 32*x^13 +
      59*x^14 + 32*x^15 + 47*x^16 + 21*x^18 + 9*x^19 + 11*x^20 + 400*x^21)) := by
    have : 0 ≤ 63-50*x := by linarith only [h]
    positivity
  linarith only [he]

lemma ninth {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 8) :
    x^23 ≤ (1+23/9*(x-1)+19/5*(x-1)^2)^9 := by
  let y := x ^ ((9 : ℝ)⁻¹)
  have hy : 0 ≤ y := by unfold y; positivity
  have h : y^9 = x := by
    simpa only [Nat.cast_ofNat] using rpow_inv_natCast_pow hx (by decide : 9 ≠ 0)
  have ht : y ≤ 63/50 := by
    by_contra! hh
    have hm := pow_lt_pow_left₀ hh (by norm_num : (0:ℝ) ≤ 63/50) (by decide : 9 ≠ 0)
    rw [h] at hm
    linarith only [hm,hu]
  have hs := polynomial hy ht
  rw [h] at hs
  exact le_trans (le_of_eq (show x^23 = (y^23)^9 by rw [← h]; ring))
    (pow_le_pow_left₀ (by positivity) hs 9)

def major (L : ℝ) := 3.176 + (L-8)/4

lemma major_pow {L : ℝ} (hL : 8 ≤ L) : L^5 ≤ (major L)^9 := by
  let t := L-8
  have ht : 0 ≤ t := sub_nonneg.mpr hL
  have h : 0 ≤ (3.176+t/4)^9 - (t+8)^5 := by
    ring_nf
    positivity
  exact sub_nonneg.mp (by simpa only [major,t,sub_add_cancel] using h)

end
end Solution.Spectrum
