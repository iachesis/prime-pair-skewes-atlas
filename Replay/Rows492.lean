import Replay.Rows491

namespace Crossing.Replay.Rows492

theorem passed : checkAll (band 8481482201 9933335969) = true := by native_decide

theorem checked : checkAll (through 9933335969) = true := accumulate Rows491.checked passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 9933335969).length = 492 := by decide +kernel

theorem certified : ∀ r ∈ through 9933335969,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows492
