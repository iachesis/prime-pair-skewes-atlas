import Crossing.Short

namespace Crossing

def checkAll (rows : List (Nat × Certificate)) : Bool :=
  rows.all fun row => checkCertificate row.1 row.2

theorem batch_sound (rows : List (Nat × Certificate)) (h : checkAll rows = true) :
    ∀ row ∈ rows, Gap6.FirstCrossingWithCount row.1 row.2.p row.2.count ∧
      Gap6.IsFirstRealCrossing row.1 row.2.p := by
  intro row hm
  exact checkCertificate_sound _ _ (List.all_eq_true.mp h row hm)

namespace Replay

def through (hi : Nat) := certificates.filter fun r => decide (r.2.p ≤ hi)
def band (lo hi : Nat) :=
  certificates.filter fun r => decide (lo < r.2.p ∧ r.2.p ≤ hi)

theorem base : checkAll (through 100000) = true := short_checked

theorem accumulate {lo hi : Nat} (prev : checkAll (through lo) = true)
    (next : checkAll (band lo hi) = true) : checkAll (through hi) = true := by
  unfold checkAll at *
  refine List.all_eq_true.mpr ?_
  intro r hr
  obtain ⟨mem, hhi⟩ := List.mem_filter.mp hr
  by_cases h : r.2.p ≤ lo
  · exact List.all_eq_true.mp prev r (List.mem_filter.mpr ⟨mem, decide_eq_true h⟩)
  · exact List.all_eq_true.mp next r (List.mem_filter.mpr
      ⟨mem, decide_eq_true ⟨Nat.lt_of_not_ge h, of_decide_eq_true hhi⟩⟩)

-- Compare a long row to the input as a whole, including the stated rank.
deriving instance DecidableEq for Certificate

theorem single {lo hi d : Nat} {c : Certificate}
    (shape : band lo hi = [(d,c)]) (passed : checkCertificate d c = true) :
    checkAll (band lo hi) = true := by
  rw [shape]
  simpa [checkAll] using passed

end Replay
end Crossing

namespace Crossing.Replay

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row340 : band 9933335969 31443064297 = [(340, ⟨31443064297,110676831⟩)] := by decide +kernel
theorem row414 : band 31443064297 51318171287 = [(414, ⟨51318171287,255137130⟩)] := by decide +kernel
theorem row760 : band 51318171287 53143431919 = [(760, ⟨53143431919,177496782⟩)] := by decide +kernel
theorem row954 : band 53143431919 87381199643 = [(954, ⟨87381199643,404299722⟩)] := by decide +kernel
theorem full : through 87381199643 = certificates := by decide +kernel

end Crossing.Replay
