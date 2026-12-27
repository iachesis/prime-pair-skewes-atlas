import Replay.Gap760Part3

namespace Crossing.Replay.Rows495

theorem last : finish 760 ⟨53143431919,177496782⟩ 196608 Gap760Part3.stop = true := by
  native_decide

theorem accepted : checkCertificate 760 ⟨53143431919,177496782⟩ = true := by
  rw [finish_eq (c := ⟨53143431919,177496782⟩) Gap760Part3.reached (by decide)]
  exact last

theorem passed : checkAll (band 51318171287 53143431919) = true :=
  single row760 accepted

theorem checked : checkAll (through 53143431919) = true := accumulate Rows494.checked passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 53143431919).length = 495 := by decide +kernel

theorem certified : ∀ r ∈ through 53143431919,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows495
