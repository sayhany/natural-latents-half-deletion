import Solution.Coupling.Racing

/-!
# Conditional entropy before and after fixing a map

The race furnishes a random deterministic function of the word. Its
output, the test replica, and the word have the same joint law as in
the clipping experiment. Conditioning on the selected function can
only decrease any conditional entropy of these observations.
-/

namespace Solution.Coupling
open stoch_to_det FiniteInfo Finset
noncomputable section

variable {E Ω α β : Type} [Fintype E] [DecidableEq E] [Fintype Ω]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [DecidableEq E] in
lemma mean_le {r : E → ℝ} (hr : IsPMF r)
    {x : ℝ} (f : E → ℝ) (h : ∀ e, x ≤ f e) : x ≤ ∑ e, r e * f e := by
  calc
    x = ∑ e, r e * x := by rw [← sum_mul,one hr,one_mul]
    _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (hr.nonneg e)

lemma mean_conditional {r : E → ℝ} (hr : IsPMF r) {m : Ω → ℝ} (hm : IsPMF m)
    (Y : E × Ω → α) (Z : E × Ω → β) :
    ∑ e, r e * condH (fun x => Y (e,x)) (fun x => Z (e,x)) m ≤
      condH Y Z (fun i => r i.1 * m i.2) := by
  let q := fun i : E × Ω => r i.1 * m i.2
  have hq : IsPMF q := by
    refine ⟨fun i => mul_nonneg (hr.nonneg _) (hm.nonneg _),?_⟩
    simp only [mass,Fintype.sum_prod_type,q,← mul_sum,one hm,mul_one,one hr]
  have ht : condH Y (fun i => (Z i,i.1)) q ≤ condH Y Z q :=
    (condH_equiv_cond hq Y (fun i => (i.1,Z i)) (Equiv.prodComm _ _)).le.trans
      (condH_pair_condition_le hq Y Prod.fst Z)
  apply le_trans _ ht
  have he : Hvar (fun i => (Y i,Z i,i.1)) q = Hvar (fun i => ((Y i,Z i),i.1)) q :=
    Hvar_equiv hq (fun i => ((Y i,Z i),i.1)) (Equiv.prodAssoc _ _ _)
  simp only [condH,mul_sub,sum_sub_distrib,he]
  unfold q
  rw [Hvar_seed_product hr hm (fun e x => (Y (e,x),Z (e,x))),
    Hvar_seed_product hr hm (fun e x => Z (e,x))]
  exact le_of_eq (by ring)

variable [DecidableEq Ω] {p : Ω → ℝ} (V : NLatent p) (g : Plan V)
  {r : (Ω → Label V) → ℝ}

abbrev View := Label V × V.ι × Ω
abbrev Maps := (Ω → Label V) × V.ι × Ω

def realize (u : Maps V) : View V := (u.1 u.2.2,u.2)

def observe (i : Space V) : View V := (C V i,B V i,X V i)

lemma realize_law (he : ∀ x, push (fun f => f x) r = channel V g x) :
    push (realize V) (fun u => r u.1 * V.joint u.2) = resolved V g := by
  apply law_by_test
  intro h
  rw [Fintype.sum_prod_type,sum_comm,Fintype.sum_prod_type (α₁ := Label V),sum_comm (s := (univ : Finset (Label V)))]
  apply sum_congr rfl
  intro z _
  have ht := sum_push_mul (fun f : Ω → Label V => f z.2) r (fun c => h (c,z))
  rw [he] at ht
  have hh := congrArg (V.joint z * ·) ht.symm
  simp only [mul_sum,← mul_assoc] at hh
  simpa only [realize,resolved,extendLaw,mul_comm (V.joint z)] using hh

lemma average (hr : IsPMF r) (he : ∀ x, push (fun f => f x) r = channel V g x)
    (Y : View V → α) (Z : View V → β) :
    ∑ f, r f * condH (fun i => Y (f i.2,i)) (fun i => Z (f i.2,i)) V.joint ≤
      condH (Y ∘ observe V) (Z ∘ observe V) (experiment V g) := by
  have ht := mean_conditional hr V.joint_isPMF (Y ∘ realize V) (Z ∘ realize V)
  rw [← condH_push_source,realize_law V g he,← resolved_eq,condH_push_source] at ht
  exact ht

end
end Solution.Coupling
