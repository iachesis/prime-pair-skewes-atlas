import Replay.Rows486

namespace Crossing.Replay.Rows489

theorem passed : checkAll (band 1996345459 4023216713) = true := by native_decide

theorem checked : checkAll (through 4023216713) = true := accumulate Rows486.checked passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 4023216713).length = 489 := by decide +kernel

theorem certified : ∀ r ∈ through 4023216713,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows489
