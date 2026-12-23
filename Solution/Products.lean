import stoch_to_det.NVarCoordinates
import stoch_to_det.Toolkit

/-!
# Binary product laws and total correlation

We use total correlation as the divergence to the product of the marginals.
All logarithms in information quantities are base two.
-/

namespace Solution.Signals
open stoch_to_det Finset
noncomputable section

abbrev Bit := Fin 2
abbrev Cube (n : ℕ) := Fin n → Bit

variable {n : ℕ}

def tensor (q : Fin n → Bit → ℝ) (x : Cube n) := ∏ i, q i (x i)

def marg (r : Cube n → ℝ) (i : Fin n) := push (coordinateView i) r

def tc (r : Cube n → ℝ) := (∑ i, H (marg r i)) - H r

def deficit (r : Cube n → ℝ) := ∑ i, (1 - H (marg r i))

lemma mass_one {α : Type} [Fintype α] {p : α → ℝ} (hp : IsPMF p) :
    ∑ x, p x = 1 := hp.total

lemma bit_mass {p : Bit → ℝ} (hp : IsPMF p) : p 0 + p 1 = 1 := by
  simpa [Fin.sum_univ_two] using mass_one hp

lemma bit_H_le {p : Bit → ℝ} (hp : IsPMF p) : H p ≤ 1 := by
  simpa [Bit, lg] using H_le_card hp

lemma tensor_pmf {q : Fin n → Bit → ℝ} (hq : ∀ i, IsPMF (q i)) : IsPMF (tensor q) := by
  refine ⟨fun x => prod_nonneg fun i _ => (hq i).nonneg _, ?_⟩
  unfold mass tensor
  rw [← Fintype.prod_sum q]
  simp [fun i => mass_one (hq i)]

lemma marg_pmf {r : Cube n → ℝ} (hr : IsPMF r) (i : Fin n) : IsPMF (marg r i) :=
  isPMF_push hr

lemma deficit_nonneg {r : Cube n → ℝ} (hr : IsPMF r) : 0 ≤ deficit r :=
  sum_nonneg fun i _ => sub_nonneg.mpr (bit_H_le (marg_pmf hr i))

lemma marg_tensor {q : Fin n → Bit → ℝ} (hq : ∀ i, IsPMF (q i)) (i : Fin n) :
    marg (tensor q) i = q i := by
  funext b
  let g := fun (j : Fin n) (v : Bit) => q j v * (if j = i then if v = b then 1 else 0 else 1)
  calc
    marg (tensor q) i b = ∑ x : Cube n, ∏ j, g j (x j) := by
      rw [marg, push, sum_filter]
      apply sum_congr rfl
      intro x _
      unfold g
      rw [prod_mul_distrib, prod_eq_single i (f := fun j => if j = i then
          if x j = b then (1 : ℝ) else 0 else 1)]
      · by_cases h : x i = b <;> simp [tensor, coordinateView, h]
      · intro j _ hj
        simp [hj]
      · simp
    _ = ∏ j, ∑ v, g j v := (Fintype.prod_sum g).symm
    _ = q i b := by
      rw [prod_eq_single i]
      · simp [g]
      · intro j _ hj
        simp [g, hj, mass_one (hq j)]
      · simp

lemma H_neg {α : Type} [Fintype α] {p : α → ℝ} (hp : IsPMF p) :
    H p = -(∑ x, p x * lg (p x)) := by
  simp [H, hp.total, lg_eq_log_div]

lemma KL_eq {α : Type} [Fintype α] {p q : α → ℝ}
    (hp : IsPMF p) (hac : AbsCont p q) :
    KL p q = -(∑ x, p x * lg (q x)) - H p := by
  rw [H_neg hp, neg_sub_neg, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : p x = 0
  · simp [hx]
  · have hq : q x ≠ 0 := mt (hac x) hx
    rw [lg_eq_log_div, Real.log_div hx hq, lg_eq_log_div, lg_eq_log_div]
    ring

lemma ac_marg {r : Cube n → ℝ} (hr : IsPMF r) : AbsCont r (tensor (marg r)) := by
  intro x hx
  by_contra h
  have hpos := lt_of_le_of_ne (hr.nonneg x) (Ne.symm h)
  have hh : 0 < tensor (marg r) x := by
    apply prod_pos
    intro i _
    apply hpos.trans_le
    unfold marg push
    exact single_le_sum (fun y _ => hr.nonneg y) (mem_filter.mpr ⟨mem_univ x, rfl⟩)
  exact hh.ne' hx

lemma tc_eq_KL {r : Cube n → ℝ} (hr : IsPMF r) :
    tc r = KL r (tensor (marg r)) := by
  rw [KL_eq hr (ac_marg hr)]
  unfold tc
  congr 1
  have hid (i : Fin n) : H (marg r i) = -(∑ x, r x * lg (marg r i (x i))) := by
    rw [H_neg (marg_pmf hr i)]
    exact congrArg Neg.neg (sum_push_mul (coordinateView i) r (fun b => lg (marg r i b)))
  simp_rw [hid]
  rw [sum_neg_distrib, sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hx : r x = 0
  · simp [hx]
  · have hn : ∀ i ∈ (univ : Finset (Fin n)), marg r i (x i) ≠ 0 := by
      intro i hi hi0
      exact hx (ac_marg hr x (prod_eq_zero hi hi0))
    rw [← mul_sum, tensor, lg, Real.logb_prod _ _ hn]

lemma tc_tensor {q : Fin n → Bit → ℝ} (hq : ∀ i, IsPMF (q i)) : tc (tensor q) = 0 := by
  have h : marg (tensor q) = q := funext (marg_tensor hq)
  rw [tc_eq_KL (tensor_pmf hq), h]
  apply sum_eq_zero
  intro x _
  by_cases hx : tensor q x = 0
  · simp [hx]
  · simp [hx]

lemma H_tensor {q : Fin n → Bit → ℝ} (hq : ∀ i, IsPMF (q i)) :
    H (tensor q) = ∑ i, H (q i) := by
  have h := tc_tensor hq
  unfold tc at h
  simp_rw [marg_tensor hq] at h
  exact (sub_eq_zero.mp h).symm

lemma tv_sq_le_KL {α : Type} [Fintype α] [DecidableEq α] {p q : α → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (hac : AbsCont p q) :
    2 * tvDist p q ^ 2 ≤ KL p q := by
  apply le_trans _ (pinsker hp hq hac)
  have h : 2 ≤ 2 / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

lemma tv_sq_le_tc {r : Cube n → ℝ} (hr : IsPMF r) :
    2 * tvDist r (tensor (marg r)) ^ 2 ≤ tc r := by
  rw [tc_eq_KL hr]
  exact tv_sq_le_KL hr (tensor_pmf (marg_pmf hr)) (ac_marg hr)

lemma tc_nonneg {r : Cube n → ℝ} (hr : IsPMF r) : 0 ≤ tc r :=
  le_trans (by positivity) (tv_sq_le_tc hr)

lemma bit_var {q : Bit → ℝ} (hq : IsPMF q) :
    1 - 2 * (1 - H q) ≤ 4 * q 0 * q 1 := by
  let fair : Bit → ℝ := fun _ => 1 / 2
  have hf : IsPMF fair := ⟨fun _ => by norm_num [fair], by norm_num [mass, Fin.sum_univ_two, fair]⟩
  have hac : AbsCont q fair := fun x h => by norm_num [fair] at h
  have hk : KL q fair = 1 - H q := by
    rw [KL_eq hq hac]
    simp [fair, mass_one hq]
  have ht : tvDist q fair = |q 0 - 1/2| := by
    have h : q 1 - 1/2 = -(q 0 - 1/2) := by linarith [bit_mass hq]
    unfold tvDist fair
    rw [Fin.sum_univ_two, h, abs_neg]
    ring
  have h := tv_sq_le_KL hq hf hac
  rw [hk, ht, sq_abs] at h
  nlinarith [congrArg (fun z => q 0 * z) (bit_mass hq)]

end
end Solution.Signals
