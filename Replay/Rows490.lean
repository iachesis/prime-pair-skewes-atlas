import Replay.Rows489

namespace Crossing.Replay.Rows490

theorem passed : checkAll (band 4023216713 8150929151) = true := by native_decide

theorem checked : checkAll (through 8150929151) = true := accumulate Rows489.checked passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 8150929151).length = 490 := by decide +kernel

theorem certified : ∀ r ∈ through 8150929151,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows490
