import Solution.Replica

/-!
# A quadratic upper bound

Charge the loss of marginal information only n-1 times, since the full
entropy contributes with the opposite sign. The entropy of the extra code
given the latent is charged twice, once in total correlation and once for
the worst deletion. Combining with the replica bound gives, for n ≥ 3,

  T ≤ (1 + 194 n (n-1)) τ.
-/

namespace Solution.Replicas
open stoch_to_det FiniteInfo Finset
noncomputable section

section Processing

variable {Ω α β γ δ : Type} [Fintype Ω]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  {m : Ω → ℝ}

lemma process (hm : IsPMF m) (A : Ω → α) (X : Ω → β) (Z : Ω → γ) (f : β → δ) :
    condMI A (fun w => f (X w)) Z m ≤ condMI A X Z m := by
  have h := condMI_comp_right_eq_of_injective hm A X Z (fun x => (f x, x))
    (fun _ _ he => congrArg Prod.snd he)
  rw [condMI_pair_right hm] at h
  exact (le_add_of_nonneg_right (condMI_nonneg hm A X (fun w => (Z w, f (X w))))).trans h.le

lemma entropy_gap (hm : IsPMF m) (Y : Ω → α) (A : Ω → β) (G : Ω → γ) :
    condH Y G m - condH Y A m = condMI A Y G m - condMI G Y A m := by
  have h : condH Y (fun w => (A w, G w)) m = condH Y (fun w => (G w, A w)) m :=
    condH_equiv_cond hm Y (fun w => (G w, A w)) (Equiv.prodComm _ _)
  rw [condMI_comm hm A Y, condMI_comm hm G Y, condMI_eq_condH_sub_pair hm,
    condMI_eq_condH_sub_pair hm, h]
  ring

lemma recover (hm : IsPMF m) (A : Ω → α) (X : Ω → β) (Z : Ω → γ) (f : β → δ) :
    condH (fun w => f (X w)) Z m ≤ condMI A X Z m + condH (fun w => f (X w)) A m := by
  let G := fun w => f (X w)
  have h : condMI A G Z m ≤ condMI A X Z m := process hm A X Z f
  rw [condMI_comm hm, condMI_eq_condH_sub_pair hm] at h
  have ht : condH G (fun w => (A w, Z w)) m ≤ condH G A m :=
    (condH_equiv_cond hm G (fun w => (Z w, A w)) (Equiv.prodComm _ _)).le.trans
      (condH_pair_condition_le hm G Z A)
  change condH G Z m ≤ _ + condH G A m
  linarith

end Processing

variable {n : ℕ} {α δ : Type} [Fintype α] [DecidableEq α] [Inhabited α]
  [Fintype δ] [DecidableEq δ] {p : Source n α → ℝ}

def lost (V : NLatent p) (code : Source n α → δ) :=
  condMI Prod.fst Prod.snd (fun w => code w.2) V.joint

def extra (V : NLatent p) (code : Source n α → δ) :=
  condH (fun w => code w.2) Prod.fst V.joint

lemma cond_lift (V : NLatent p) {β : Type} [Fintype β] [DecidableEq β]
    (f : Source n α → β) (g : Source n α → δ) :
    condH (fun w : V.ι × Source n α => f w.2) (fun w => g w.2) V.joint = condH f g p := by
  have h := condH_push_source Prod.snd f g V.joint
  rw [V.push_snd_joint] at h
  exact h.symm

lemma hard_tc_charge (V : NLatent p) (code : Source n α → δ) :
    nCondTC (fun i => coordinateView (alpha := α) i) p code ≤
      conditionalTC V + (n - 1 : ℝ) * lost V code + extra V code := by
  let A := fun w : V.ι × Source n α => w.1
  let X := fun w : V.ι × Source n α => w.2
  let G := fun w => code (X w)
  have hm := V.joint_isPMF
  have hi (i : Fin n) :
      condH (coordinateView i) code p - condH (fun w => X w i) A V.joint ≤ lost V code := by
    rw [← cond_lift V]
    change condH (fun w => X w i) G V.joint - _ ≤ _
    rw [entropy_gap hm]
    exact (sub_le_self _ (condMI_nonneg hm G _ A)).trans
      (process hm A X G (fun x => x i))
  have hs := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hfull : condH (fun x : Source n α => x) code p - condH X A V.joint =
      lost V code - extra V code := by
    rw [← cond_lift V]
    change condH X G V.joint - _ = condMI A X G V.joint - condH G A V.joint
    rw [entropy_gap hm, condMI_eq_condH_sub_pair hm G X A,
      condH_function_of_condition_zero hm G (fun w => (X w, A w)) (fun z => code z.1) (fun _ => rfl), sub_zero]
  unfold nCondTC
  change _ ≤ ((∑ i, condH (fun w => X w i) A V.joint) - condH X A V.joint) + _ + _
  linarith only [hs, hfull]

section ArbitraryBudget
variable {m : ℕ} [Nonempty (DeletionSet n m)]

omit [Nonempty (DeletionSet n m)] in
lemma full_cost (V : NLatent p) (D : DeletionSet n m) :
    condMI Prod.fst Prod.snd (fun w => survivorBlockView D w.2) V.joint = cost V D := by
  let S := fun w : V.ι × Source n α => survivorBlockView D w.2
  change condMI Prod.fst Prod.snd S V.joint = cost V D
  let f := fun x : Source n α => (deletedBlockView D x, survivorBlockView D x)
  have hf : Function.Injective f := deleted_survivor_injective D
  unfold cost
  rw [condMI_eq_condH_sub_pair V.joint_isPMF, condMI_eq_condH_sub_pair V.joint_isPMF]
  have h₁ := condH_eq_of_mutual_recode_condition V.joint_isPMF Prod.fst Prod.snd
    (fun w => (w.2, S w)) (fun x => (x, survivorBlockView D x)) Prod.fst
    (fun _ => rfl) (fun _ => rfl)
  have h₂ := condH_eq_of_mutual_recode_condition V.joint_isPMF Prod.fst Prod.snd
    (fun w => f w.2) f (Function.invFun f) (fun _ => rfl)
    (fun w => Function.leftInverse_invFun hf w.2)
  exact congrArg (fun z => condH Prod.fst S V.joint - z) (h₁.trans h₂.symm)

lemma hard_recovery_charge (V : NLatent p) (code : Source n α → δ) (D : DeletionSet n m) :
    condH code (survivorBlockView D) p ≤ worstFor m V + extra V code := by
  rw [← cond_lift V]
  let S := fun w : V.ι × Source n α => survivorBlockView D w.2
  apply (recover V.joint_isPMF Prod.fst Prod.snd S code).trans
  apply add_le_add_left
  have h := full_cost V D
  exact h.le.trans (le_sup' (cost V) (mem_univ D))

/-- Reindex the attained image by representative source words. -/
lemma any_code (hp : IsPMF p) (code : Source n α → δ) :
    deletionMaxT (m := m) p ≤ deletionMaxHardScore (m := m) p code := by
  let e := Fintype.equivFin (Source n α)
  let enc := e ∘ Function.invFun code
  let dec := code ∘ e.symm
  let g := enc ∘ code
  have hdec (x : Source n α) : dec (g x) = code x := by
    simpa only [dec, g, enc, Function.comp_apply, Equiv.symm_apply_apply] using
      (Function.invFun_eq (f := code) (b := code x) ⟨x, rfl⟩)
  have hcond {β : Type} [Fintype β] [DecidableEq β] (f : Source n α → β) :
      condH f g p = condH f code p :=
    condH_eq_of_mutual_recode_condition hp f code g enc dec (fun _ => rfl) hdec
  apply (deletionMaxT_le_code (m := m) hp g).trans_eq
  unfold deletionMaxHardScore nCondTC
  simp_rw [hcond]
  congr 1
  apply sup'_congr univ_nonempty rfl
  intro D _
  exact condH_eq_of_mutual_recode_left hp code g _ enc dec (fun _ => rfl) hdec

end ArbitraryBudget

variable [Nonempty (DeletionSet n 1)]

def coefficient (n : ℕ) : ℝ := 1 + 194 * n * max 2 ((n : ℝ) - 1)

lemma upper_per_latent (hp : IsPMF p) (hn : 1 ≤ n) (V : NLatent p) :
    deletionMaxT (m := 1) p ≤ coefficient n * V.deletionMaxScore (m := 1) := by
  obtain ⟨code, hc⟩ := V.exists_hardCode_oneSided
  have htc := hard_tc_charge V code
  have hmax := sup'_le univ_nonempty (fun D : DeletionSet n 1 => condH code (survivorBlockView D) p)
    (fun D _ => hard_recovery_charge V code D)
  let a := max 2 ((n : ℝ) - 1)
  have ha : 2 ≤ a := le_max_left _ _
  have hb : (n : ℝ) - 1 ≤ a := le_max_right _ _
  have hl : 0 ≤ lost V code := condMI_nonneg V.joint_isPMF _ _ _
  have he : 0 ≤ extra V code := condH_nonneg V.joint_isPMF _ _
  have hloss : lost V code + extra V code ≤ 194 * (n * V.deletionMaxScore (m := 1)) := by
    rw [NVarTwoVariableInput.oneSidedFactor_eq] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (defect_le_score hn V) (by norm_num))
  apply (any_code (m := 1) hp code).trans
  apply (add_le_add htc hmax).trans
  have hcharge : (n - 1 : ℝ) * lost V code + 2 * extra V code ≤
      a * (194 * (n * V.deletionMaxScore (m := 1))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hloss (by linarith : 0 ≤ a))
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hb hl) (mul_le_mul_of_nonneg_right ha he)
  change _ ≤ (1 + 194 * n * a) * (conditionalTC V + worst V)
  change _ ≤ a * (194 * (n * (conditionalTC V + worst V))) at hcharge
  linarith only [hcharge]

theorem quadratic_upper (hp : IsPMF p) (hn : 1 ≤ n) :
    deletionMaxT (m := 1) p ≤ coefficient n * deletionMaxTau (m := 1) p := by
  let : Nonempty (NLatent p) := ⟨NLatent.const hp⟩
  have hc : 0 ≤ coefficient n := by unfold coefficient; positivity
  rw [deletionMaxTau, Real.mul_iInf_of_nonneg hc]
  exact le_ciInf (upper_per_latent hp hn)

end
end Solution.Replicas
