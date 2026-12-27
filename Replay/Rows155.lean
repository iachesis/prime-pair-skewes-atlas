import Replay.Table

namespace Crossing.Replay.Rows155

theorem passed : checkAll (band 100000 419789) = true := by native_decide

theorem checked : checkAll (through 419789) = true := accumulate base passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 419789).length = 155 := by decide +kernel

theorem certified : ∀ r ∈ through 419789,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows155
