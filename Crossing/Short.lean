import Crossing.Controls
import Crossing.Coverage

namespace Crossing

def shortRows := certificates.filter fun row => decide (row.2.p ≤ 100000)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem short_size : shortRows.length = 55 := by decide +kernel

theorem short_checked :
    shortRows.all (fun row => checkCertificate row.1 row.2) = true := by native_decide

theorem short_sound : ∀ row ∈ shortRows,
    Gap6.FirstCrossingWithCount row.1 row.2.p row.2.count ∧
      Gap6.IsFirstRealCrossing row.1 row.2.p := by
  intro row hm
  exact checkCertificate_sound _ _ (List.all_eq_true.mp short_checked row hm)

theorem controls_sound : ∀ row ∈ controls,
    Gap6.FirstCrossingWithCount row.1 row.2.p row.2.count ∧
      Gap6.IsFirstRealCrossing row.1 row.2.p := by
  rintro ⟨d, c⟩ hm
  exact checkCertificate_sound d c (List.all_eq_true.mp small_controls (d, c) hm)

#print axioms controls_sound
#print axioms short_size
#print axioms short_sound
end Crossing
