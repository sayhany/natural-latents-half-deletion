import Solution.Certificate.Soft

/-!
# Certificate for 4 binary variables and 2 deletions

The two rows give the full joint counts. Each price row corresponds
to the deletion in the same position. All inequalities involving
these data are checked by kernel reduction. The last deletion
occurs twice because two price vectors are useful for that survivor.
-/

namespace Solution.Certificate.Four

def data : Table 4 2 9 7 where
  word := ![![0,0,0,0],
      ![0,0,1,0],
      ![0,1,0,0],
      ![1,0,0,0],
      ![1,0,1,1],
      ![1,1,0,0],
      ![1,1,0,1],
      ![1,1,1,0],
      ![1,1,1,1]]
  left := ![19056374,11091,8383362,12045399,178,11026157,230307,33541,1469]
  right := ![2358,129,19559,641658,285085,11602884,10589171,9273546,16797733]
  hide := ![![false,false,true,true],
      ![false,true,false,true],
      ![false,true,true,false],
      ![true,false,false,true],
      ![true,false,true,false],
      ![true,true,false,false],
      ![true,true,false,false]]
  obs := ![![0,0,2,1,1,3,3,3,3],
      ![0,2,0,1,3,1,1,3,3],
      ![0,0,0,1,3,1,3,1,3],
      ![0,2,1,0,2,1,1,3,3],
      ![0,0,1,0,2,1,3,1,3],
      ![0,1,0,0,3,0,2,1,3],
      ![0,1,0,0,3,0,2,1,3]]
  pivot := 5
  price := ![![1527068651180625,4940044159816,1007416063084331,1267998014333831,80915444546219,1713783307192801,717173123458260,658171090299782,1450669754422672],
      ![1120007360822892,4940044159816,1007416063084331,1267998014333831,45811535011799,1627760617372656,1164744546029088,658171090299782,1450669754422672],
      ![1527068651180625,4940044159816,598063269440451,1267998014333831,45811535011799,1682442917574831,717173123458261,1069771187566111,1450669754422672],
      ![1529360154466772,4940044159816,1007416063084331,750974635431774,80915444546219,1778426343023586,1164744546029088,658171090299782,1450669754422672],
      ![1010045272278568,4940044159816,1007416063084331,1267998014333831,80915444546219,1830981177303353,717173123458261,1069771187566111,1450669754422672],
      ![1529360154466772,4940044159816,598063269440451,750974635431774,45811535011799,1712627825352652,1164744546029088,1069771187566111,1450669754422672],
      ![602983981920835,4940044159816,1007416063084331,1267998014333831,80915444546219,1712627825352652,1164744546029088,1069771187566111,1415565844888252]]
  floor := 1169417862001376
  ceiling := 373840451933228

theorem law : Valid data := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hex : ∀ a b c d : Bool, number ![a,b,c,d] = 2 →
        ∃ r, data.hide r = ![a,b,c,d] := by decide +kernel
    intro f hf
    have ht : f = ![f 0,f 1,f 2,f 3] := by funext i; fin_cases i <;> rfl
    rw [ht] at hf ⊢
    exact hex _ _ _ _ hf
  · decide +kernel

set_option maxHeartbeats 4000000 in
lemma rows : ∀ r, affordable data r := by decide +kernel

set_option maxHeartbeats 50000000 in
lemma cells : ∀ a b c d e f g h i : Bool, checks data ![a,b,c,d,e,f,g,h,i] := by
  intro a b c d e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

open stoch_to_det

theorem lower [Nonempty (DeletionSet 4 2)] :
    391/125 * deletionMaxTau (m := 2) data.law < deletionMaxT (m := 2) data.law := by
  refine ratio law ?_ rows (by norm_num) ?_
  · intro s
    have ht : s = ![s 0,s 1,s 2,s 3,s 4,s 5,s 6,s 7,s 8] := by funext i; fin_cases i <;> rfl
    rw [ht]
    exact cells _ _ _ _ _ _ _ _ _
  norm_num [data]

end Solution.Certificate.Four
