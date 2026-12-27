import Replay.Rows496

namespace Crossing

theorem checked : checkAll certificates = true := by
  rw [← Replay.full]
  exact Replay.Rows496.checked

theorem table_sound :
    certificates.map Prod.fst = requiredGaps ∧
    ∀ row ∈ certificates, Gap6.FirstCrossingWithCount row.1 row.2.p row.2.count ∧
      Gap6.IsFirstRealCrossing row.1 row.2.p :=
  ⟨coverage, batch_sound certificates checked⟩

#print axioms table_sound
end Crossing
