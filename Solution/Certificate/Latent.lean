import Solution.Certificate.Bounds

/-!
# Score identity for the latent given by the two rows
-/

namespace Solution.Certificate
open stoch_to_det FiniteInfo Finset Real
noncomputable section

open Signals
variable {n m k e : ℕ} {T : Table n m k e}

variable (h : Valid T)

def row (T : Table n m k e) (b : Bool) := if b then T.left else T.right

include h in
lemma row_pos (b : Bool) : 0 < den (row T b) := by
  unfold row
  split
  · exact h.left
  exact h.right

include h in
lemma component {w : Fin k → ℕ} (hw : 0 < den w) (x : Cube n) :
    ((den w : ℝ) / den T.weights) * T.source w x = push T.word (prob w (den T.weights)) x := by
  unfold Table.source pm push prob
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have ht := h.positive
  field_simp

def model : NLatent T.law where
  ι := Bool
  fin := inferInstance
  dec := inferInstance
  prior := fun b => den (row T b) / (den T.weights : ℝ)
  prior_isPMF := by
    refine ⟨fun _ => by positivity,?_⟩
    change (∑ b, (den (row T b) : ℝ) / den T.weights) = 1
    rw [Fintype.sum_bool,← add_div,← Nat.cast_add]
    change (den T.left + den T.right : ℕ) / (den T.weights : ℝ) = 1
    rw [← den_add,div_self]
    exact_mod_cast h.positive.ne'
  comp := fun b => T.source (row T b)
  comp_isPMF := fun b => isPMF_push (normalized (row_pos h b))
  mixture := by
    intro x
    rw [Fintype.sum_bool,component h (row_pos h true),component h (row_pos h false)]
    simp [Table.law,Table.source,pm,prob,push,Table.weights,row,add_div,sum_add_distrib]

def hiddenCost (D : DeletionSet n m) (p : Cube n → ℝ) :=
  H p - Hvar (survivorBlockView D) p

lemma info_eq {p : Cube n → ℝ} (V : NLatent p) (D : DeletionSet n m) :
    condMI (fun w : V.ι × Cube n => w.1) (fun w => deletedBlockView D w.2)
        (fun w => survivorBlockView D w.2) V.joint =
      hiddenCost D p - ∑ v, V.prior v * hiddenCost D (V.comp v) := by
  let f : Fin 1 → Cube n → Cube n := fun _ => deletedBlockView D
  let g : Fin 1 → Cube n → Cube n := fun _ => survivorBlockView D
  have he := V.condMI_view (f := f) (g := g) 0
  have hc {r : Cube n → ℝ} (hr : IsPMF r) : condH (f 0) (g 0) r = hiddenCost D r := by
    unfold condH
    rw [H_inj hr (deleted_survivor_injective D)]
    rfl
  rw [hc V.base_isPMF] at he
  simp_rw [fun v => hc (V.comp_isPMF v)] at he
  exact he

def rowCost (T : Table n m k e) (D : DeletionSet n m) (w : Fin k → ℕ) :=
  factor w * (tc (T.source w) - hiddenCost D (T.source w))

lemma mixture_score (D : DeletionSet n m) :
    factor T.weights * ((∑ b, (model h).prior b * tc ((model h).comp b)) +
        (hiddenCost D T.law - ∑ b, (model h).prior b * hiddenCost D ((model h).comp b))) =
      factor T.weights * hiddenCost D T.law + rowCost T D T.left + rowCost T D T.right := by
  have ht := h.positive
  have hm (b : (model h).ι) : factor T.weights * (model h).prior b =
      factor (row T b) := by
    change factor T.weights * (den (row T b) / (den T.weights : ℝ)) = _
    unfold factor
    field_simp
  rw [show ∀ a b c : ℝ, a+(b-c) = b+(a-c) by intros; ring,← sum_sub_distrib,mul_add,mul_sum]
  simp_rw [← mul_sub,← mul_assoc,hm]
  rw [add_assoc]
  congr 1
  exact Fintype.sum_bool _

end
end Solution.Certificate
