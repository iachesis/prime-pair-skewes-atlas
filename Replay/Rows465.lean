import Replay.Rows425

namespace Crossing.Replay.Rows465

theorem passed : checkAll (band 26041357 123407399) = true := by native_decide

theorem checked : checkAll (through 123407399) = true := accumulate Rows425.checked passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 123407399).length = 465 := by decide +kernel

theorem certified : ∀ r ∈ through 123407399,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows465
