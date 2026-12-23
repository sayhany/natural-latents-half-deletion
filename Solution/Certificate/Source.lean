import Solution.Certificate.Bits
import Solution.Scores

/-!
# A finite binary law with a two-valued latent

The two weight vectors are joint counts for the two values of
the latent. For each deletion there is an observation index
for every atom. The observations need only preserve equality
of the survivors on the listed atoms.
-/

namespace Solution.Certificate
open stoch_to_det FiniteInfo Finset Real
noncomputable section

open Signals
variable {n m k e : ℕ}

structure Table (n m k e : ℕ) where
  word : Fin k → Cube n
  left : Fin k → ℕ
  right : Fin k → ℕ
  hide : Fin e → Fin n → Bool
  obs : Fin e → Fin k → ℕ
  pivot : Fin k
  price : Fin e → Fin k → ℕ
  floor : ℕ
  ceiling : ℕ

def den (w : Fin k → ℕ) := total k w
def pm (w : Fin k → ℕ) := prob w (den w)
lemma normalized {w : Fin k → ℕ} (h : 0 < den w) : IsPMF (pm w) := prob_pmf h rfl

def Table.weights (T : Table n m k e) (j : Fin k) := T.left j + T.right j
lemma den_add (T : Table n m k e) : den T.weights = den T.left + den T.right := by
  simp [den,total_eq,Table.weights,sum_add_distrib]

def Table.source (T : Table n m k e) (w : Fin k → ℕ) := push T.word (pm w)
def Table.law (T : Table n m k e) := T.source T.weights
def hidden (f : Fin n → Bool) := univ.filter (fun i => f i)
def number (f : Fin n → Bool) := total n fun i => (f i).toNat

lemma number_eq (f : Fin n → Bool) : number f = (hidden f).card := by
  have h (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simp [number,total_eq,hidden,h]

structure Valid (T : Table n m k e) : Prop where
  left : 0 < den T.left
  right : 0 < den T.right
  unique : ∀ i j, (∀ a, T.word i a = T.word j a) → i = j
  size : ∀ r, number (T.hide r) = m
  all : ∀ f, number f = m → ∃ r, T.hide r = f
  agree : ∀ r i j, T.obs r i = T.obs r j ↔
    ∀ a, T.hide r a = false → T.word i a = T.word j a

namespace Valid

variable {T : Table n m k e} (h : Valid T)

include h in
lemma positive : 0 < den T.weights := by
  rw [den_add]
  exact Nat.add_pos_left h.left _

include h in
lemma probability : IsPMF T.law := isPMF_push (normalized h.positive)

def deletion (r : Fin e) : DeletionSet n m :=
  ⟨hidden (T.hide r), (number_eq _).symm.trans (h.size r)⟩

lemma covers (D : DeletionSet n m) : ∃ r, h.deletion r = D := by
  let f (i : Fin n) := decide (i ∈ D.val)
  have hf : hidden f = D.val := by ext; simp [f,hidden]
  obtain ⟨r,hr⟩ := h.all f (by rw [number_eq,hf,D.property])
  exact ⟨r,Subtype.ext (show hidden (T.hide r) = D.val by rw [hr,hf])⟩

lemma classes (r : Fin e) (i j : Fin k) :
    T.obs r i = T.obs r j ↔ survivorBlockView (h.deletion r) (T.word i) =
      survivorBlockView (h.deletion r) (T.word j) := by
  rw [h.agree]
  constructor
  · intro h'
    funext a
    cases ha : T.hide r a <;>
      simp [survivorBlockView,maskOn,deletion,hidden,ha,fun h₀ => h' a h₀]
  · intro h' a ha
    simpa [survivorBlockView,maskOn,deletion,hidden,ha] using congrFun h' a

end Valid

end
end Solution.Certificate
