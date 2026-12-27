import Replay.Rows155

namespace Crossing.Replay.Rows255

theorem passed : checkAll (band 419789 1397857) = true := by native_decide

theorem checked : checkAll (through 1397857) = true := accumulate Rows155.checked passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 1397857).length = 255 := by decide +kernel

theorem certified : ∀ r ∈ through 1397857,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows255
