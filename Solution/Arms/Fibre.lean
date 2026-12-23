import Solution.Arms.Binary
import stoch_to_det.NVarReplica

/-!
# Binary observations in one fibre

Keep the actual probabilities as weights in each fibre, including
fibres of mass zero. Entropy and mutual information in this library
are homogeneous on finite measures.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

variable {Ω β γ : Type} [Fintype Ω] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] {p : Ω → ℝ}

def cut (p : Ω → ℝ) (g : Ω → β) (z : β) := fun w => if g w = z then p w else 0

omit [Fintype β] in
lemma cut_meas (hp : IsPMF p) (g : Ω → β) (z : β) : IsFinMeas (cut p g z) := by
  intro w
  unfold cut
  split
  · exact hp.nonneg w
  exact le_rfl

lemma H_formula (hp : IsFinMeas p) : H p = ∑ x, term (p x) - term (mass p) := by
  have ht (x) : p x * lg (mass p / p x) = term (p x) + p x * lg (mass p) := by
    by_cases hx : p x = 0
    · simp [hx,term_zero]
    have hm : 0 < mass p := (lt_of_le_of_ne (hp x) (Ne.symm hx)).trans_le
      (single_le_sum (fun i _ => hp i) (mem_univ x))
    rw [term,lg_eq_log_div,log_div hm.ne' hx,lg_eq_log_div,lg_eq_log_div]
    ring
  rw [H]
  simp only [ht,sum_add_distrib,← sum_mul]
  unfold term mass
  rw [sub_neg_eq_add]

lemma H_meas_nonneg (hp : IsFinMeas p) : 0 ≤ H p := by
  apply sum_nonneg
  intro x _
  by_cases hx : p x = 0
  · simp [hx]
  have h : 1 ≤ mass p / p x := (one_le_div ((hp x).lt_of_ne (Ne.symm hx))).mpr
    (single_le_sum (fun i _ => hp i) (mem_univ x))
  rw [lg_eq_log_div]
  exact mul_nonneg (hp x) (div_nonneg (log_nonneg h) (log_pos one_lt_two).le)

lemma two_entropy {w : Bool → ℝ} (hw : IsFinMeas w) :
    H w = mix (w true) (w false) := by
  rw [H_formula hw,mass,Fintype.sum_bool,Fintype.sum_bool,mix]

lemma cond_cut (hp : IsPMF p) (f : Ω → γ) (g : Ω → β) :
    condH f g p = ∑ z, H (push f (cut p g z)) := by
  rw [condH,Hvar_pair_eq_sum_fibers hp f g]
  unfold cut
  ring

lemma cut_le (hp : IsPMF p) (f : Ω → γ) (g : Ω → β) (z : β) :
    H (push f (cut p g z)) ≤ condH f g p := by
  rw [cond_cut hp]
  exact single_le_sum (fun y _ => H_meas_nonneg (isFinMeas_push (cut_meas hp g y)))
    (mem_univ z)

lemma project (hp : IsPMF p) (f : Ω → γ) (g : Ω → β) (h : γ → Bool) :
    condH (fun w => h (f w)) g p ≤ condH f g p := by
  have hh := H_push_le (f := fun z : γ × β => (h z.1,z.2))
    (isPMF_push (f := fun w => (f w,g w)) hp)
  rw [push_push] at hh
  exact sub_le_sub hh le_rfl

lemma pair_entropy (hp : IsFinMeas p) (f g : Ω → Bool) (q x y : ℝ)
    (h₀ : push (fun i => (f i,g i)) p (false,false) = q)
    (h₁ : push (fun i => (f i,g i)) p (true,false) = x)
    (h₂ : push (fun i => (f i,g i)) p (false,true) = y)
    (h₃ : push (fun i => (f i,g i)) p (true,true) = 0) :
    MI f g p = mix x (q+y) - mix x q := by
  let r := push (fun i => (f i,g i)) p
  have hr : IsFinMeas r := isFinMeas_push hp
  have hf : push f p = push Prod.fst r := by unfold r; rw [push_push]; rfl
  have hg : push g p = push Prod.snd r := by unfold r; rw [push_push]; rfl
  rw [MI,Hvar,Hvar,Hvar,hf,hg,H_formula (isFinMeas_push hr),
    H_formula (isFinMeas_push hr),H_formula hr,mass_push,mass_push]
  have hfst (b) : push Prod.fst r b = r (b,true) + r (b,false) := by
    cases b <;> simp [push,sum_filter,Fintype.sum_prod_type]
  have hsnd (b) : push Prod.snd r b = r (true,b) + r (false,b) := by
    cases b <;> simp [push,sum_filter,Fintype.sum_prod_type]
  change r (false,false) = q at h₀
  change r (true,false) = x at h₁
  change r (false,true) = y at h₂
  change r (true,true) = 0 at h₃
  simp only [mass,Fintype.sum_prod_type,Fintype.sum_bool,hfst,hsnd,h₀,h₁,h₂,h₃,
    zero_add,term_zero,mix]
  rw [add_comm y q,show y + (x+q) = x + (q+y) by ring]
  ring

end
end Solution.Arms
