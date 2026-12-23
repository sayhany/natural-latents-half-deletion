import Solution.Spectrum.Mixture

/-!
# Logarithmic prices of the two regions

Both powers charge 23/5 times the stochastic score. On the
reserved region there is a surcharge of twice the information.
Both estimates subtract 18/5 times the same relative entropy.
-/

namespace Solution.Spectrum
open stoch_to_det Finset Real Rounding
noncomputable section

open Coupling (draw draw_pmf joint_draw)

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {p : Words n α → ℝ} (V : NLatent p)
variable (O : Offer (amplitude V))

def mainCost (x : Words n α) := log (p x) - 2 * log (O.t * tensor O.u x)

def tailCost (x : Words n α) :=
  log (p x) - 2 * log (1 - O.t) - prediction V x + (4 * info V x + 2 * log 2)

def bill (x : Words n α) :=
  4.6 * soft V x + 2 * info V x - 3.6 * (log (p x) - log (O.z x))

lemma main_pos {x : Words n α} (hx : p x ≠ 0) (hc : x ∈ O.C) :
    O.z x ≠ 0 ∧ 0 < O.t * tensor O.u x := by
  have h := (pow_pos (amplitude_pos V hx) 23).trans_le (O.main x hc)
  refine ⟨fun hz => by simp [hz] at h,?_⟩
  have ht := pos_of_mul_pos_right h (pow_nonneg (O.nn x) 9)
  exact (show Odd 5 from ⟨2,rfl⟩).pow_pos_iff.mp ht

lemma tail_pos {x : Words n α} (hx : p x ≠ 0) (hc : x ∈ O.Cᶜ) :
    O.z x ≠ 0 ∧ 0 < 1 - O.t := by
  have h := (mul_pos (pow_pos zero_lt_two 5) (pow_pos (amplitude_pos V hx) 18)).trans_le (O.tail x hc)
  refine ⟨fun hz => by simp [hz] at h,?_⟩
  have ht := pos_of_mul_pos_right h (pow_nonneg (O.nn x) 9)
  exact (show Odd 5 from ⟨2,rfl⟩).pow_pos_iff.mp ht

lemma main_bound {x : Words n α} (hx : p x ≠ 0) (hc : x ∈ O.C) :
    mainCost V O x ≤ bill V O x := by
  obtain ⟨hz,ht⟩ := main_pos V O hx hc
  have hh := log_le_log (pow_pos (amplitude_pos V hx) _) (O.main x hc)
  rw [log_mul (pow_ne_zero _ hz) (pow_ne_zero _ ht.ne'),log_pow,log_pow,log_pow] at hh
  push_cast at hh
  unfold mainCost bill
  linarith only [hh,soft_bound V hx,info_nn V x]

lemma tail_bound {x : Words n α} (hx : p x ≠ 0) (hc : x ∈ O.Cᶜ) :
    tailCost V O x ≤ bill V O x := by
  obtain ⟨hz,ht⟩ := tail_pos V O hx hc
  have ha := amplitude_pos V hx
  have hh := log_le_log (mul_pos (pow_pos zero_lt_two 5) (pow_pos ha _)) (O.tail x hc)
  rw [log_mul (pow_ne_zero _ hz) (pow_ne_zero _ ht.ne'),
    log_mul (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ ha.ne'),log_pow,log_pow,log_pow,log_pow] at hh
  push_cast at hh
  have hs := soft_bound V hx
  unfold tailCost bill soft at *
  linarith only [hh,hs]

lemma pricing :
    (∑ x ∈ O.C, p x * mainCost V O x) + (∑ x ∈ O.Cᶜ, p x * tailCost V O x) ≤
      4.6 * budget V + 2 * ∑ x, p x * info V x := by
  have hp := mixture_pmf V
  have bound (C : Finset (Words n α)) (f : Words n α → ℝ)
      (h : ∀ x, p x ≠ 0 → x ∈ C → f x ≤ bill V O x) :
      ∑ x ∈ C, p x * f x ≤ ∑ x ∈ C, p x * bill V O x := by
    apply sum_le_sum
    intro x hx
    by_cases hz : p x = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (h x hz hx) (hp.nonneg x)
  apply (add_le_add (bound O.C _ (fun _ => main_bound V O))
    (bound O.Cᶜ _ (fun _ => tail_bound V O))).trans
  rw [sum_add_sum_compl]
  have ha : AbsCont p O.z := by
    intro x hx
    by_contra hn
    by_cases hc : x ∈ O.C
    · exact (main_pos V O hn hc).1 hx
    exact (tail_pos V O hn (mem_compl.mpr hc)).1 hx
  have hh := sum_le_sum (s := univ) fun x _ => weighted_log (hp.nonneg x) (O.nn x) (ha x)
  rw [sum_sub_distrib,one hp] at hh
  have hd : 0 ≤ ∑ x, p x * (log (p x) - log (O.z x)) := by
    simp only [mul_sub,sum_sub_distrib] at hh ⊢
    linarith only [hh,O.mass]
  simp only [bill,mul_sub (p _) _ (3.6*_),mul_add,mul_left_comm (p _) (4.6:ℝ),
    mul_left_comm (p _) (2:ℝ),mul_left_comm (p _) (3.6:ℝ),
    sum_add_distrib,sum_sub_distrib,← mul_sum (a := (4.6:ℝ)),← mul_sum (a := (2:ℝ)),
    ← mul_sum (a := (3.6:ℝ)),soft_mean]
  linarith only [hd]

end
end Solution.Spectrum
