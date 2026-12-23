import Solution.Arms.Mass
import Solution.Arms.Fibre

/-!
# Two disjoint arms

Make m binary coordinates available to each of two branches.
The product on each arm has probability t of zero in every
active position, with t raised to m equal to base. Mix this
product with a single atom at the shared origin.
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section

structure Layout (n m : ℕ) where
  block : Bool → DeletionSet n m
  disjoint (b : Bool) : Disjoint (block b).1 (block (!b)).1
  t : ℝ
  pos : 0 < t
  small : t ≤ 1
  pow : t^m = base

variable {n m : ℕ} (L : Layout n m)

lemma layout_exists (hm : 0 < m) (hn : 2*m ≤ n) : Nonempty (Layout n m) := by
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (n := m) (by simp; omega)
  obtain ⟨T,hT,hT'⟩ := exists_subset_card_eq
    (s := Sᶜ) (n := m) (by rw [card_compl,Fintype.card_fin,hS]; omega)
  have hd : Disjoint T S := Finset.disjoint_left.mpr fun _ ht hs => mem_compl.mp (hT ht) hs
  refine ⟨⟨fun b => if b then ⟨T,hT'⟩ else ⟨S,hS⟩,?_,base ^ ((m:ℝ)⁻¹),?_,?_,?_⟩⟩
  · intro b; cases b
    · exact hd.symm
    · exact hd
  · exact Real.rpow_pos_of_pos base_pos _
  · exact Real.rpow_le_one base_pos.le (by norm_num [base]) (by positivity)
  exact Real.rpow_inv_natCast_pow base_pos.le hm.ne'

def row (b : Bool) (i : Fin n) : Bit → ℝ :=
  let u := if i ∈ (L.block b).1 then L.t else 1
  ![u,1-u]

def raw (b : Bool) := tensor (row L b)

def branch (b : Bool) (x : Cube n) :=
  retain * raw L b x + if x = 0 then 1-retain else 0

def law (x : Cube n) := (1/2)*branch L true x + (1/2)*branch L false x

lemma row_pmf (b : Bool) (i : Fin n) : IsPMF (row L b i) := by
  constructor
  · intro v
    fin_cases v <;> simp [row] <;> split <;> linarith only [L.pos,L.small]
  simp [mass,Fin.sum_univ_two,row]

lemma raw_pmf (b : Bool) : IsPMF (raw L b) := tensor_pmf (row_pmf L b)

lemma branch_pmf (b : Bool) : IsPMF (branch L b) := by
  constructor
  · intro x
    apply add_nonneg (mul_nonneg rate_pos.le ((raw_pmf L b).nonneg x))
    split
    · exact sub_nonneg.mpr rate_le
    exact le_rfl
  simp [mass,branch,sum_add_distrib,← mul_sum,mass_one (raw_pmf L b)]

lemma law_pmf : IsPMF (law L) := by
  have h (b) := branch_pmf L b
  refine ⟨fun x => add_nonneg (mul_nonneg (by norm_num) ((h true).nonneg x))
    (mul_nonneg (by norm_num) ((h false).nonneg x)),?_⟩
  norm_num [mass,law,sum_add_distrib,← mul_sum,mass_one (h true),mass_one (h false)]

abbrev latent : NLatent (law L) where
  ι := Bool
  fin := inferInstance
  dec := inferInstance
  prior := fun _ => 1/2
  prior_isPMF := ⟨fun _ => by norm_num, by norm_num [mass]⟩
  comp := branch L
  comp_isPMF := branch_pmf L
  mixture := by intro x; rw [Fintype.sum_bool]; rfl

def inside (b : Bool) (x : Cube n) := ∀ i, i ∉ (L.block b).1 → x i = 0

lemma support {b : Bool} {x : Cube n} (h : branch L b x ≠ 0) : inside L b x := by
  by_cases hx : x = 0
  · subst x
    exact fun _ _ => rfl
  have h : raw L b x ≠ 0 := fun he => by simp [branch,hx,he] at h
  intro i hi
  have hn : row L b i (x i) ≠ 0 := fun hz => h (prod_eq_zero (mem_univ i) hz)
  generalize x i = j at *
  fin_cases j
  · rfl
  simp [row,hi] at hn

lemma support_law {x : Cube n} (h : law L x ≠ 0) : ∃ b, inside L b x := by
  by_cases ht : branch L true x = 0
  · have hf : branch L false x ≠ 0 := by intro hf; simp [law,ht,hf] at h
    exact ⟨false,support L hf⟩
  exact ⟨true,support L ht⟩

lemma contained {b : Bool} {x : Cube n} (hx : inside L b x) {T : Finset (Fin n)}
    (ht : (L.block b).1 ⊆ T) : maskOn T x = x := by
  ext i
  by_cases hi : i ∈ T
  · simp [maskOn,hi]
  simp [maskOn,hi,hx i (fun h => hi (ht h))]

lemma silent {b : Bool} {x : Cube n} (hx : inside L b x) {T : Finset (Fin n)}
    (ht : Disjoint (L.block b).1 T) : maskOn T x = 0 := by
  funext i
  by_cases hi : i ∈ T
  · simp [maskOn,hi,hx i (fun h => disjoint_left.mp ht h hi)]
  rw [maskOn,if_neg hi]
  rfl

lemma zero_mask (T : Finset (Fin n)) : maskOn T (0 : Cube n) = 0 := by
  funext i
  unfold maskOn
  split <;> rfl

end
end Solution.Arms
