import Solution.Arms.Layout

/-!
# Entropy of the hidden branch from a masked word

A nonzero view identifies the branch. For the zero view the two
weights are explicit products, one factor for each visible position
of the corresponding arm.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

variable {n m : ℕ} (L : Layout n m)

lemma mask_support {b : Bool} {x : Cube n} (h : inside L b x) (T : Finset (Fin n)) :
    inside L b (maskOn T x) := by
  intro i hi
  by_cases ht : i ∈ T
  · simp [maskOn,ht,h i hi]
  rw [maskOn,if_neg ht]; rfl

lemma common_zero {b : Bool} {x : Cube n} (h : inside L b x) (h' : inside L (!b) x) :
    x = 0 := by
  have hm := contained L h (Subset.refl _)
  have hs := silent L h' (L.disjoint b).symm
  exact hm.symm.trans hs

lemma mask_eq (x : Cube n) (T : Finset (Fin n)) :
    maskOn T x = 0 ↔ ∀ i ∈ T, x i = 0 := by
  constructor
  · intro he i hi
    simpa [maskOn,hi] using congrFun he i
  intro h
  funext i
  by_cases hi : i ∈ T
  · simp [maskOn,hi,h i hi]
  rw [maskOn,if_neg hi]
  rfl

lemma raw_view (b : Bool) (T : Finset (Fin n)) :
    push (maskOn T) (raw L b) 0 = L.t ^ ((L.block b).1 ∩ T).card := by
  let f := fun i v => row L b i v * (if i ∈ T ∧ v ≠ 0 then 0 else 1)
  have hh (x : Cube n) : (if maskOn T x = 0 then raw L b x else 0) =
      ∏ i, f i (x i) := by
    by_cases h : maskOn T x = 0
    · rw [if_pos h,raw,tensor]
      apply prod_congr rfl
      intro i _
      have hn : ¬(i ∈ T ∧ x i ≠ 0) := fun he => he.2 ((mask_eq x T).mp h i he.1)
      simp [f,hn]
    rw [if_neg h,eq_comm]
    rw [mask_eq] at h
    push Not at h
    obtain ⟨i,hi,hx⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [f,hi,hx])
  have hi (i : Fin n) : ∑ v, f i v = if i ∈ (L.block b).1 ∩ T then L.t else 1 := by
    by_cases h : i ∈ T
    · simp [f,h,row]
    simp [f,h,mass_one (row_pmf L b i)]
  rw [push,sum_filter]
  simp only [hh,← Fintype.prod_sum f,hi,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

lemma view_mass (b : Bool) (T : Finset (Fin n)) :
    push (maskOn T) (branch L b) 0 = blank (L.t ^ ((L.block b).1 ∩ T).card) := by
  rw [blank,← raw_view L b T,push,push]
  simp [branch,sum_add_distrib,← mul_sum,zero_mask,add_comm]

lemma raw_zero (b : Bool) : raw L b 0 = base := by
  have h := raw_view L b univ
  rw [inter_univ,(L.block b).property,L.pow,
    show maskOn univ = (fun x : Cube n => x) by funext x i; simp [maskOn],push_id] at h
  exact h

lemma branch_zero (b : Bool) : branch L b 0 = q := by
  rw [branch,raw_zero,if_pos rfl,← zero_price,blank,add_comm]

lemma law_zero : law L 0 = q := by
  rw [law,branch_zero,branch_zero]; ring

def view (T : Finset (Fin n)) (w : Bool × Cube n) := maskOn T w.2
def posterior (T : Finset (Fin n)) (z : Cube n) :=
  push Prod.fst (cut (latent L).joint (view T) z)

lemma posterior_eq (T : Finset (Fin n)) (z : Cube n) (b : Bool) :
    posterior L T z b = 1/2 * push (maskOn T) (branch L b) z := by
  change (∑ w : Bool × Cube n with w.1 = b, if maskOn T w.2 = z then
    1/2 * branch L w.1 w.2 else 0) = _
  rw [sum_filter,Fintype.sum_prod_type,sum_eq_single b]
  · simp [push,sum_filter,mul_sum]
  · intro c _ h; simp [h]
  · simp

lemma posterior_off (T : Finset (Fin n)) (z : Cube n) (b : Bool) (hz : ¬ inside L b z) :
    posterior L T z b = 0 := by
  rw [posterior_eq]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro x hx
  by_contra hn
  have h : maskOn T x = z := (mem_filter.mp hx).2
  exact hz (h ▸ mask_support L (support L hn) T)

def weight (T : Finset (Fin n)) (b : Bool) := 1/2 * blank (L.t ^ ((L.block b).1 ∩ T).card)

lemma entropy_view (T : Finset (Fin n)) :
    condH Prod.fst (view T) (latent L).joint = mix (weight L T true) (weight L T false) := by
  have hp := (latent L).joint_isPMF
  have h (z) : H (posterior L T z) =
      mix (posterior L T z true) (posterior L T z false) :=
    two_entropy (isFinMeas_push (cut_meas hp (view T) z))
  rw [cond_cut hp]
  change (∑ z, H (posterior L T z)) = _
  rw [sum_eq_single (0 : Cube n)]
  · rw [h,posterior_eq,posterior_eq,view_mass,view_mass]
    rfl
  · intro z _ hz
    rw [h]
    by_cases hu : inside L true z
    · have hf : ¬ inside L false z := fun hh => hz (common_zero L hu hh)
      rw [posterior_off L T z false hf,mix_symm,mix_zero]
    rw [posterior_off L T z true hu,mix_zero]
  · simp

end
end Solution.Arms
