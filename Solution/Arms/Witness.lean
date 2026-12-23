import Solution.Arms.Hard
import Challenge.A3

/-!
# Uniform lower bound with binary letters
-/

namespace Solution.Arms
open stoch_to_det FiniteInfo Signals Finset Real
noncomputable section


lemma weaken {j : ℕ} {c d : ℝ} (h : A3Challenge.LowerAt j d) (hle : c ≤ d) :
    A3Challenge.LowerAt j c := by
  obtain ⟨k,p,hp,hd⟩ := h
  let : Nonempty (NLatent p) := ⟨NLatent.const hp⟩
  have hn : 0 ≤ A3Challenge.tau p := le_ciInf fun W => W.deletionMaxScore_nonneg
  exact ⟨k,p,hp,(mul_le_mul_of_nonneg_right hle hn).trans_lt hd⟩

theorem lower_large (j : ℕ) (hm : 2 ≤ A3Challenge.half j) :
    A3Challenge.LowerAt j (69/25) := by
  obtain ⟨L⟩ := layout_exists (n := j+2) (m := A3Challenge.half j)
    (by unfold A3Challenge.half; omega) (by unfold A3Challenge.half; omega)
  have he : (69/25 : ℝ) * (branchRate (A3Challenge.half j) (1-L.t) + 0.214396) <
      target (A3Challenge.half j) (1-L.t) := by
    unfold branchRate target
    split_ifs <;> linarith only [L.pos,L.small]
  refine ⟨1,law L,law_pmf L,?_⟩
  exact (mul_le_mul_of_nonneg_left (cheap L hm) (by norm_num :
    (0:ℝ) ≤ 69/25)).trans_lt (he.trans_le (expensive L hm))

end
end Solution.Arms
