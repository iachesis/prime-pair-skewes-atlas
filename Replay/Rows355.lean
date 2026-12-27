import Replay.Rows255

namespace Crossing.Replay.Rows355

theorem passed : checkAll (band 1397857 5301469) = true := by native_decide

theorem checked : checkAll (through 5301469) = true := accumulate Rows255.checked passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 5301469).length = 355 := by decide +kernel

theorem certified : ∀ r ∈ through 5301469,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows355
