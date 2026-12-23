import Solution.Arms.Fibre

/-!
# A linear lower bound on binary mutual information

Use Pinsker separately in the two rows and take a tangent to
each square. We keep all weights unnormalized, so this applies
directly to one cell of a hard code.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section


def pairLaw (u v : ℝ) (a : Bool) := if a then u else v

lemma row_trade {u v b c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 < b) (hc : 0 < c)
    (h : b+c=1) (t : ℝ) :
    4*t*(u-(u+v)*b)-2*(u+v)*t^2 ≤
      log 2 * (-(u*lg b + v*lg c) - mix u v) := by
  rcases (add_nonneg hu hv).eq_or_lt with he|he
  · have h₁ : u = 0 := by linarith
    have h₂ : v = 0 := by linarith
    simp [h₁,h₂,mix_zero]
  let P := pairLaw (u/(u+v)) (v/(u+v))
  let Q := pairLaw b c
  have hp : IsPMF P := by
    refine ⟨fun i => ?_,?_⟩
    · unfold P pairLaw; split <;> positivity
    simp [mass,P,pairLaw,← add_div,div_self he.ne']
  have hq : IsPMF Q := by
    refine ⟨fun i => ?_,?_⟩
    · unfold Q pairLaw; split <;> positivity
    simp [mass,Q,pairLaw,h]
  have ha : AbsCont P Q := by
    intro i
    cases i <;> simp [Q,pairLaw,hb.ne',hc.ne']
  have htv : tvDist P Q ^ 2 = (u/(u+v)-b)^2 := by
    have hv' : v/(u+v)-c = -(u/(u+v)-b) := by
      have : u/(u+v) + v/(u+v) = 1 := by rw [← add_div,div_self he.ne']
      linarith
    simp only [tvDist,Fintype.sum_bool,P,Q,pairLaw,if_true,Bool.false_eq_true,if_false,
      hv',abs_neg]
    rw [← two_mul,mul_div_cancel_left₀ _ two_ne_zero,sq_abs]
  have hs : (u+v)*H P = mix u v := by
    rw [← H_smul hp.nonneg he.le,two_entropy (fun i => mul_nonneg he.le (hp.nonneg i))]
    simp [P,pairLaw,mul_div_cancel₀ _ he.ne']
  have hd := pinsker hp hq ha
  rw [htv,KL_eq hp ha,Fintype.sum_bool,div_mul_eq_mul_div,div_le_iff₀ (log_pos one_lt_two)] at hd
  have hf := mul_le_mul_of_nonneg_left hd he.le
  change (u+v) * (2 * (u/(u+v)-b)^2) ≤
    (u+v) * ((-(u/(u+v)*lg b + v/(u+v)*lg c) - H P) * log 2) at hf
  rw [← mul_assoc (u+v) _ (log 2),mul_sub,mul_neg,mul_add,
    ← mul_assoc (u+v) _ (lg b),← mul_assoc (u+v) _ (lg c),hs,
    mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ he.ne'] at hf
  rw [mul_comm (log 2)]
  apply le_trans _ hf
  have ht := mul_nonneg he.le (sq_nonneg (t-(u/(u+v)-b)))
  have he' := mul_div_cancel₀ u he.ne'
  linarith only [ht,congrArg (fun w => t*w) he']

lemma four_trade {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (t : ℝ) :
    4*t*(x*w-y*z)-2*t^2*(x+y+z+w)*(x+y)*(z+w) ≤
      log 2 * (mix (x+z) (y+w) - mix x y - mix z w) := by
  have h₀ : 0 ≤ 2*t^2*(x+y+z+w)*(x+y)*(z+w) := by positivity
  rcases (add_nonneg hx hz).eq_or_lt with hb|hb
  · have ex : x = 0 := by linarith
    have ez : z = 0 := by linarith
    simpa [ex,ez,mix_zero] using h₀
  rcases (add_nonneg hy hw).eq_or_lt with hc|hc
  · have ey : y = 0 := by linarith
    have ew : w = 0 := by linarith
    have hm (a : ℝ) : mix a 0 = 0 := by rw [mix_symm,mix_zero]
    simpa [ey,ew,hm] using h₀
  let M := x+z+(y+w)
  let b := (x+z)/M
  let c := (y+w)/M
  have hM : 0 < M := add_pos hb hc
  have hp : 0 < b := div_pos hb hM
  have hq : 0 < c := div_pos hc hM
  have hbc : b+c = 1 := by unfold b c; rw [← add_div,div_self hM.ne']
  have he : mix (x+z) (y+w) = -((x+z)*lg b+(y+w)*lg c) := by
    change term (x+z) + term (y+w) - term M = _
    simp only [term,b,c,lg_eq_log_div,log_div hb.ne' hM.ne',log_div hc.ne' hM.ne']
    unfold M
    ring
  have ha := row_trade hx hy hp hq hbc (t*(z+w))
  have hd := row_trade hz hw hp hq hbc (-t*(x+y))
  rw [he]
  linarith only [ha,hd]

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (f g : Ω → Bool)

def table (p : Ω → ℝ) (i j : Bool) := push (fun x => (f x,g x)) p (i,j)

lemma fst_sum (p : Ω → ℝ) (i : Bool) :
    push f p i = table f g p i true + table f g p i false := by
  rw [show push f p = push Prod.fst (push (fun x => (f x,g x)) p) by rw [push_push]; rfl]
  rw [push,sum_filter,Fintype.sum_prod_type]
  cases i <;> simp [table]

lemma snd_sum (p : Ω → ℝ) (i : Bool) :
    push g p i = table f g p true i + table f g p false i := by
  rw [show push g p = push Prod.snd (push (fun x => (f x,g x)) p) by rw [push_push]; rfl]
  rw [push,sum_filter,Fintype.sum_prod_type]
  simp [table]

lemma info_eq (hp : IsFinMeas p) :
    MI f g p = mix (table f g p true true+table f g p false true)
        (table f g p true false+table f g p false false) -
      mix (table f g p true true) (table f g p true false) -
      mix (table f g p false true) (table f g p false false) := by
  have h₁ : mass (push g p) = mass (push (fun x => (f x,g x)) p) := by rw [mass_push,mass_push]
  unfold mass at h₁
  rw [Fintype.sum_bool,snd_sum f g p true,snd_sum f g p false] at h₁
  rw [MI,Hvar,Hvar,Hvar,two_entropy (isFinMeas_push hp),two_entropy (isFinMeas_push hp),
    H_formula (isFinMeas_push hp),fst_sum f g p true,fst_sum f g p false,snd_sum f g p true,
    snd_sum f g p false,mass,← h₁,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,mix,table]
  rw [show ∀ a b c d : ℝ, a + b + (c+d) = a + c + (b+d) from fun _ _ _ _ => by ring]
  ring

lemma tangent (hp : IsFinMeas p) (t : ℝ) :
    let x := table f g p true true
    let y := table f g p true false
    let z := table f g p false true
    let w := table f g p false false
    4*t*(x*w-y*z)-2*t^2*(x+y+z+w)*(x+y)*(z+w) ≤ log 2 * MI f g p := by
  rw [info_eq f g hp]
  exact four_trade (isFinMeas_push hp _) (isFinMeas_push hp _)
    (isFinMeas_push hp _) (isFinMeas_push hp _) t

end
end Solution.Arms
