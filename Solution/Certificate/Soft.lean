import Solution.Certificate.Latent
import Solution.Certificate.Hard

/-!
# Verifying the stochastic score and the strict ratio
-/

namespace Solution.Certificate
open stoch_to_det FiniteInfo Finset Real
noncomputable section

open Signals
variable {n m k e : ℕ} {T : Table n m k e}

def debit (T : Table n m k e) (r : Fin e) (w : Fin k → ℕ) :=
  total n (fun i => high w full (fun j => T.word j i)) + high w full (T.obs r)

abbrev affordable (T : Table n m k e) (r : Fin e) :=
  high T.weights full id + debit T r T.left + debit T r T.right ≤
    T.ceiling + low T.weights full (T.obs r) +
      2 * low T.left full id + 2 * low T.right full id

variable (h : Valid T)

lemma row_limit (r : Fin e) {w : Fin k → ℕ} (hw : 0 < den w) :
    rowCost T (h.deletion r) w + 2 * low w full id ≤ debit T r w := by
  have hs := sum_le_sum (s := univ) fun a _ => range_column hw T a
  rw [← mul_sum] at hs
  simp only [debit,total_eq,Nat.cast_add,Nat.cast_sum]
  unfold rowCost tc hiddenCost
  linarith only [hs,(range_word h hw).1,(range_view h hw r).2]

lemma limit (r : Fin e) (hr : affordable T r) :
    factor T.weights * hiddenCost (h.deletion r) T.law +
      rowCost T (h.deletion r) T.left + rowCost T (h.deletion r) T.right ≤ T.ceiling := by
  unfold affordable at hr
  have ha := Nat.cast_le (α := ℝ) |>.mpr hr
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ha
  unfold hiddenCost Table.law
  linarith only [ha,(range_word h h.positive).2,(range_view h h.positive r).1,
    row_limit h r h.left,row_limit h r h.right]

include h in
theorem soft [Nonempty (DeletionSet n m)] (ht : ∀ r, affordable T r) :
    factor T.weights * deletionMaxTau (m := m) T.law ≤ T.ceiling := by
  have hf := factor_pos h.positive
  have hb : BddBelow (Set.range fun V : NLatent T.law => V.deletionMaxScore (m := m)) :=
    ⟨0,by rintro _ ⟨V,rfl⟩; exact V.deletionMaxScore_nonneg⟩
  apply (mul_le_mul_of_nonneg_left (ciInf_le hb (model h)) hf.le).trans
  rw [NLatent.deletionMaxScore,tc_prior,← le_div_iff₀' hf,← le_sub_iff_add_le']
  apply sup'_le
  intro D _
  obtain ⟨r,rfl⟩ := h.covers D
  rw [le_sub_iff_add_le',le_div_iff₀' hf,info_eq,mixture_score]
  exact limit h r (ht r)

include h in
theorem ratio [Nonempty (DeletionSet n m)] (hh : ∀ s, checks T s) (hs : ∀ r, affordable T r)
    {c : ℝ} (hc : 0 ≤ c) (hv : c * T.ceiling < T.floor) :
    c * deletionMaxTau (m := m) T.law < deletionMaxT (m := m) T.law := by
  apply lt_of_mul_lt_mul_left _ (factor_pos h.positive).le
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (soft h hs) hc).trans_lt (hv.trans_le (hard h hh))

end
end Solution.Certificate
