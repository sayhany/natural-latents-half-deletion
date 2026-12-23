import Solution.Products
import stoch_to_det.NVarAlphabetFree

/-!
# Cellwise bounds on joint entropy

A hard map partitions a finite source. The joint entropy of the code
and an observation is the sum over cells of the expected information
content of their intersections with observation fibers. This lets a
single finite inequality on subsets cover codes of arbitrary size.
-/

namespace Solution.Certificate
open stoch_to_det Finset Signals
noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]

def cell (p : α → ℝ) (s : α → Bool) (f : α → γ) : ℝ :=
  ∑ i, if s i then p i * (-lg (∑ j, if s j ∧ f j = f i then p j else 0)) else 0

def fiber (g : α → β) (z : β) (x : α) := decide (g x = z)

lemma entropy {p : α → ℝ} (hp : IsPMF p) (f : α → β) :
    Hvar f p = ∑ i, p i * (-lg (push f p (f i))) := by
  rw [Hvar,H_neg (isPMF_push hp)]
  have h := sum_push_mul f p (fun b => lg (push f p b))
  simp only [mul_neg,← sum_neg_distrib,h]

lemma cell_all {p : α → ℝ} (hp : IsPMF p) (f : α → β) :
    cell p (fun _ => true) f = Hvar f p := by
  simp [cell,entropy hp f,push,sum_filter]

lemma cell_sum [Fintype γ] {p : α → ℝ} (hp : IsPMF p) (g : α → β) (f : α → γ) :
    ∑ z, cell p (fiber g z) f = Hvar (fun x => (g x,f x)) p := by
  rw [entropy hp]
  unfold cell
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (g i)]
  · simp [fiber,push,sum_filter]
  · intro z _ hz
    simp [fiber,Ne.symm hz]
  · simp

lemma cell_const {p : α → ℝ} (hp : IsPMF p) (g : α → β) :
    ∑ z, cell p (fiber g z) (fun _ => ()) = Hvar g p := by
  rw [cell_sum hp]
  exact FiniteInfo.Hvar_eq_of_mutual_recode hp _ _ (fun y => (y,())) Prod.fst (fun _ => rfl) (fun _ => rfl)

lemma total_price (g : α → β) (a : α → ℝ) :
    ∑ z, ∑ i, (if fiber g z i then a i else 0) = ∑ i, a i := by
  rw [sum_comm]
  simp [fiber]

lemma cell_recode {δ : Type} [DecidableEq δ] (p : α → ℝ) (s : α → Bool)
    (f : α → γ) (g : α → δ) (h : ∀ i j, f i = f j ↔ g i = g j) :
    cell p s f = cell p s g := by
  simp only [cell,h]

end
end Solution.Certificate
