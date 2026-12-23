import Solution.Certificate.Soft

/-!
# Certificate for 3 binary variables and 1 deletion

The two rows give the full joint counts. Each price row corresponds
to the deletion in the same position. All inequalities involving
these data are checked by kernel reduction.
-/

namespace Solution.Certificate.Three

def data : Table 3 1 8 3 where
  word := ![![0,0,0],
      ![0,0,1],
      ![0,1,0],
      ![0,1,1],
      ![1,0,0],
      ![1,0,1],
      ![1,1,0],
      ![1,1,1]]
  left := ![29128360,188597,17955693,70413,10767308,32970,8583622,272644]
  right := ![0,18,650958,149426,955,135,10547119,21651784]
  hide := ![![false,false,true],
      ![false,true,false],
      ![true,false,false]]
  obs := ![![0,0,2,2,1,1,3,3],
      ![0,2,0,2,1,3,1,3],
      ![0,2,1,3,0,2,1,3]]
  pivot := 0
  price := ![![2457721758090630,57278412301829,1485736859119565,65130240801679,1156266804583962,12841808982455,845157047990728,1610649048599961],
      ![1712748382653277,50454606246830,1514706178879899,65130240801679,1161704505347168,6835020445765,1058711053078351,1610649048599961],
      ![1922164078293263,55016335038652,881665890326333,35292549510593,1161704505347168,12841808982455,1531646049293637,1610649048599961]]
  floor := 746043118255352
  ceiling := 190742212085122

theorem law : Valid data := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hex : ∀ a b c : Bool, number ![a,b,c] = 1 →
        ∃ r, data.hide r = ![a,b,c] := by decide +kernel
    intro f hf
    have ht : f = ![f 0,f 1,f 2] := by funext i; fin_cases i <;> rfl
    rw [ht] at hf ⊢
    exact hex _ _ _ hf
  · decide +kernel

set_option maxHeartbeats 4000000 in
lemma rows : ∀ r, affordable data r := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma cells : ∀ a b c d e f g h : Bool, checks data ![a,b,c,d,e,f,g,h] := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

open stoch_to_det

theorem lower [Nonempty (DeletionSet 3 1)] :
    3911/1000 * deletionMaxTau (m := 1) data.law < deletionMaxT (m := 1) data.law := by
  refine ratio law ?_ rows (by norm_num) ?_
  · intro s
    have ht : s = ![s 0,s 1,s 2,s 3,s 4,s 5,s 6,s 7] := by funext i; fin_cases i <;> rfl
    rw [ht]
    exact cells _ _ _ _ _ _ _ _
  norm_num [data]

end Solution.Certificate.Three
