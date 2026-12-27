import Replay.Gap340Part1

namespace Crossing.Replay.Rows493

theorem last : finish 340 ⟨31443064297,110676831⟩ 65536 Gap340Part1.stop = true := by
  native_decide

theorem accepted : checkCertificate 340 ⟨31443064297,110676831⟩ = true := by
  rw [finish_eq (c := ⟨31443064297,110676831⟩) Gap340Part1.reached (by decide)]
  exact last

theorem passed : checkAll (band 9933335969 31443064297) = true :=
  single row340 accepted

theorem checked : checkAll (through 31443064297) = true := accumulate Rows492.checked passed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem size : (through 31443064297).length = 493 := by decide +kernel

theorem certified : ∀ r ∈ through 31443064297,
    Gap6.FirstCrossingWithCount r.1 r.2.p r.2.count ∧ Gap6.IsFirstRealCrossing r.1 r.2.p :=
  batch_sound _ checked

#print axioms certified

end Crossing.Replay.Rows493
