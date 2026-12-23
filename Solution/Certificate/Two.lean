import Solution.Certificate.Soft

/-!
# Certificate for 2 binary variables and 1 deletion

The two rows give the full joint counts. Each price row corresponds
to the deletion in the same position. All inequalities involving
these data are checked by kernel reduction.
-/

namespace Solution.Certificate.Two

def data : Table 2 1 4 2 where
  word := ![![0,0],
      ![0,1],
      ![1,0],
      ![1,1]]
  left := ![7856310,41896088,250174,28531]
  right := ![7851404,250022,41838978,28493]
  hide := ![![false,true],
      ![true,false]]
  obs := ![![0,0,1,1],
      ![0,1,0,1]]
  pivot := 0
  price := ![![1407498609532302,1762825653043079,1752702382478198,20619156207494],
      ![1407935582606834,1752327467665564,1763198702553781,20619156207494]]
  floor := 818831893065428
  ceiling := 287092002533844

theorem law : Valid data := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hex : ∀ a b : Bool, number ![a,b] = 1 →
        ∃ r, data.hide r = ![a,b] := by decide +kernel
    intro f hf
    have ht : f = ![f 0,f 1] := by funext i; fin_cases i <;> rfl
    rw [ht] at hf ⊢
    exact hex _ _ hf
  · decide +kernel

set_option maxHeartbeats 4000000 in
lemma rows : ∀ r, affordable data r := by decide +kernel

set_option maxHeartbeats 8000000 in
lemma cells : ∀ a b c d : Bool, checks data ![a,b,c,d] := by
  decide +kernel

open stoch_to_det

theorem lower [Nonempty (DeletionSet 2 1)] :
    713/250 * deletionMaxTau (m := 1) data.law < deletionMaxT (m := 1) data.law := by
  refine ratio law ?_ rows (by norm_num) ?_
  · intro s
    have ht : s = ![s 0,s 1,s 2,s 3] := by funext i; fin_cases i <;> rfl
    rw [ht]
    exact cells _ _ _ _
  norm_num [data]

end Solution.Certificate.Two
