import Replay.Gap954Part5

namespace Crossing.Replay.Rows496

theorem last : finish 954 ⟨87381199643,404299722⟩ 327680 Gap954Part5.stop = true := by
  native_decide

theorem accepted : checkCertificate 954 ⟨87381199643,404299722⟩ = true := by
  rw [finish_eq (c := ⟨87381199643,404299722⟩) Gap954Part5.reached (by decide)]
  exact last

theorem passed : checkAll (band 53143431919 87381199643) = true :=
  single row954 accepted

theorem checked : checkAll (through 87381199643) = true := accumulate Rows495.checked passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 87381199643).length = 496 := by decide +kernel

theorem certified : ∀ r ∈ through 87381199643,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows496
