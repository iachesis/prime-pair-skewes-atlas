import Crossing

namespace Crossing

def controls : List (Nat × Certificate) :=
  [(8, ⟨42743, 640⟩), (2, ⟨1369391, 10744⟩), (4, ⟨5206837, 33480⟩)]

theorem small_controls : controls.all (fun (d,c) => checkCertificate d c) = true := by
  native_decide

-- Wrong rank in both directions, a composite, an earlier pair, a later
-- pair with a positive discrepancy, a different gap and illegal gaps.
def invalid : List (Nat × Certificate) :=
  [(8, ⟨42743, 639⟩), (8, ⟨42743, 641⟩), (8, ⟨42744, 640⟩),
   (8, ⟨42719, 639⟩), (8, ⟨42821, 641⟩), (8, ⟨3, 1⟩), (2, ⟨42743, 640⟩),
   (0, ⟨3, 1⟩), (1, ⟨2, 1⟩)]

theorem reject_bad : invalid.all (fun (d,c) => !checkCertificate d c) = true := by
  native_decide

#print axioms small_controls
#print axioms reject_bad
end Crossing
