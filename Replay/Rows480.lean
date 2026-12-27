import Replay.Rows465

namespace Crossing.Replay.Rows480

theorem passed : checkAll (band 123407399 485878661) = true := by native_decide

theorem checked : checkAll (through 485878661) = true := accumulate Rows465.checked passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 485878661).length = 480 := by decide +kernel

theorem certified : ∀ r ∈ through 485878661,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows480
