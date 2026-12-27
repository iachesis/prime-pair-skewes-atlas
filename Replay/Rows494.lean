import Replay.Gap414Part2

namespace Crossing.Replay.Rows494

theorem last : finish 414 ⟨51318171287,255137130⟩ 131072 Gap414Part2.stop = true := by
  native_decide

theorem accepted : checkCertificate 414 ⟨51318171287,255137130⟩ = true := by
  rw [finish_eq (c := ⟨51318171287,255137130⟩) Gap414Part2.reached (by decide)]
  exact last

theorem passed : checkAll (band 31443064297 51318171287) = true :=
  single row414 accepted

theorem checked : checkAll (through 51318171287) = true := accumulate Rows493.checked passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 51318171287).length = 494 := by decide +kernel

theorem certified : ∀ r ∈ through 51318171287,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows494
