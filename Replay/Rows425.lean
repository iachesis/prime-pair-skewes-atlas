import Replay.Rows355

namespace Crossing.Replay.Rows425

theorem passed : checkAll (band 5301469 26041357) = true := by native_decide

theorem checked : checkAll (through 26041357) = true := accumulate Rows355.checked passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 26041357).length = 425 := by decide +kernel

theorem certified : ∀ r ∈ through 26041357,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows425
