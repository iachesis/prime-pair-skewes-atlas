import Replay.Rows490

namespace Crossing.Replay.Rows491

theorem passed : checkAll (band 8150929151 8481482201) = true := by native_decide

theorem checked : checkAll (through 8481482201) = true := accumulate Rows490.checked passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 8481482201).length = 491 := by decide +kernel

theorem certified : ∀ r ∈ through 8481482201,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows491
