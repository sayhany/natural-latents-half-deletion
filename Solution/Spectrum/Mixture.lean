import Solution.Spectrum.Information
import Solution.Spectrum.Offer

/-!
# The square root mixture

Write the rounding budget as an expectation over observations. At
each observation, use the posterior to compare the stochastic cost
with the log score of a mixture of square roots of products.
-/

namespace Solution.Spectrum
open stoch_to_det Finset Real Rounding
noncomputable section

open Coupling (draw draw_pmf joint_draw)

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p : Words n α → ℝ} (V : NLatent p)

def rootRow (j : V.ι) (i : Fin n) := fun a => √(marg (V.comp j) i a)

def model (j : V.ι) := prodLaw (V.comp j)

def amplitude := blend V.prior (rootRow V)

def prediction (x : Words n α) := ∑ j, draw V x j * log (model V j x)

def soft (x : Words n α) := log (p x) - prediction V x + 2 * info V x

lemma unit_root (j : V.ι) (i : Fin n) : UnitRow (rootRow V j i) := by
  have h := marg_pmf (V.comp_isPMF j) i
  refine ⟨fun _ => sqrt_nonneg _,?_⟩
  simp only [dot,rootRow,← pow_two,fun a => sq_sqrt (h.nonneg a),one h]

lemma square_tensor (u : Fin n → α → ℝ) (x : Words n α) :
    tensor (fun i a => (u i a)^2) x = tensor u x ^ 2 := by
  simp only [tensor,prod_pow]

lemma model_square (j : V.ι) (x : Words n α) :
    model V j x = tensor (rootRow V j) x ^ 2 := by
  rw [← square_tensor]
  have hh : (fun i a => (rootRow V j i a)^2) = marg (V.comp j) := by
    ext i a
    exact sq_sqrt ((marg_pmf (V.comp_isPMF j) i).nonneg a)
  rw [hh]
  rfl

lemma row_product (x : Words n α) (j : V.ι) :
    p x * draw V x j = V.prior j * V.comp j x := (joint_draw V x j).symm

lemma row_support {x : Words n α} (hx : p x ≠ 0) {j : V.ι} (hj : draw V x j ≠ 0) :
    V.prior j ≠ 0 ∧ V.comp j x ≠ 0 ∧ model V j x ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ((row_product V x j) ▸ mul_ne_zero hx hj :
    V.prior j * V.comp j x ≠ 0)
  exact ⟨h₁,h₂,mt (prod_supp (V.comp_isPMF j) x) h₂⟩

lemma term_pos {x : Words n α} (hx : p x ≠ 0) {j : V.ι} (hj : draw V x j ≠ 0) :
    0 < V.prior j * tensor (rootRow V j) x := by
  obtain ⟨hw,_,ht⟩ := row_support V hx hj
  rw [model_square] at ht
  have hd : tensor (rootRow V j) x ≠ 0 := by intro h; simp [h] at ht
  exact mul_pos ((V.prior_isPMF.nonneg j).lt_of_ne (Ne.symm hw))
    (((tensor_unit (unit_root V j)).nn x).lt_of_ne (Ne.symm hd))

lemma amplitude_pos {x : Words n α} (hx : p x ≠ 0) : 0 < amplitude V x := by
  have hn : ∃ j, draw V x j ≠ 0 := by
    by_contra! h
    have hh := one (draw_pmf V x)
    simp [h] at hh
  obtain ⟨j,hj⟩ := hn
  exact (term_pos V hx hj).trans_le (single_le_sum
    (fun i _ => mul_nonneg (V.prior_isPMF.nonneg i) ((tensor_unit (unit_root V i)).nn x))
    (mem_univ j))

lemma soft_bound {x : Words n α} (hx : p x ≠ 0) :
    log (p x) - 2 * log (amplitude V x) ≤ soft V x := by
  have hp := amplitude_pos V hx
  let s := fun j => V.prior j * tensor (rootRow V j) x / amplitude V x
  have hs : IsPMF s := by
    refine ⟨fun j => div_nonneg (mul_nonneg (V.prior_isPMF.nonneg j)
      ((tensor_unit (unit_root V j)).nn x)) hp.le,?_⟩
    rw [mass]
    simp only [s,← sum_div]
    exact div_self hp.ne'
  have ha : AbsCont (draw V x) s := by
    intro j hj
    by_contra hn
    exact (div_pos (term_pos V hx hn) hp).ne' hj
  have hd := divg_nonneg (draw_pmf V x) hs ha
  have he (j : V.ι) :
      2 * (draw V x j * (log (draw V x j) - log (s j))) =
        2 * (draw V x j * (log (draw V x j) - log (V.prior j))) -
        draw V x j * log (model V j x) + draw V x j * (2*log (amplitude V x)) := by
    by_cases hj : draw V x j = 0
    · simp [hj]
    have hh := (term_pos V hx hj).ne'
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hh
    unfold s
    rw [model_square,log_pow,log_div hh hp.ne',log_mul h₁ h₂]
    push_cast
    ring
  have hh := sum_congr (s₁ := univ) rfl (fun j _ => he j)
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,one (draw_pmf V x),one_mul] at hh
  unfold soft prediction info divg
  unfold divg at hd
  linarith only [hd,hh]

lemma info_mean :
    (∑ x, p x * info V x) = ∑ j, V.prior j * divg (V.comp j) p := by
  simp only [info,divg,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro x _
  by_cases hz : p x * draw V x j = 0
  · rw [← row_product,hz,zero_mul,zero_mul]
  obtain ⟨hx,hj⟩ := mul_ne_zero_iff.mp hz
  have he := row_product V x j
  have hn := mul_ne_zero_iff.mp (he ▸ hz : V.prior j * V.comp j x ≠ 0)
  have hl := congrArg log he
  rw [log_mul hx hj,log_mul hn.1 hn.2] at hl
  rw [he]
  congr 1
  linarith only [hl]

lemma soft_mean : (∑ x, p x * soft V x) = budget V := by
  have hm : ∑ x, p x * prediction V x =
      ∑ j, V.prior j * ∑ x, V.comp j x * log (model V j x) := by
    simp only [prediction,mul_sum,← mul_assoc,row_product]
    rw [sum_comm]
  have hl := mixture_mean V (fun x => log (p x))
  have hi := info_mean V
  simp only [soft,mul_add,mul_sub,mul_left_comm (p _) (2:ℝ),sum_sub_distrib,sum_add_distrib,
    ← mul_sum (a := (2:ℝ)),hi,hm,← hl]
  simp only [budget,total,divg,mul_sub,sum_sub_distrib,mul_add,sum_add_distrib,model]
  ring

lemma info_le : (∑ x, p x * info V x) ≤ budget V := by
  rw [info_mean,budget]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (total_nonneg (V.comp_isPMF j))) (V.prior_isPMF.nonneg j)

end
end Solution.Spectrum
