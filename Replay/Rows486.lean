import Replay.Rows480

namespace Crossing.Replay.Rows486

theorem passed : checkAll (band 485878661 1996345459) = true := by native_decide

theorem checked : checkAll (through 1996345459) = true := accumulate Rows480.checked passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 1996345459).length = 486 := by decide +kernel

theorem certified : ∀ r ∈ through 1996345459,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows486
