import Replay.Split
namespace Crossing.Replay.Tests

-- Force small cuts, including two successive transitions and a partial block.
def one := piece 16 342373 0 1 ⟨0,0⟩
def s1 := state (eval% counters one)
theorem step1 : one = some s1 := by native_decide
theorem prefix1 : Prefix 16 342373 1 s1 := extend (first _ _) (n := 1) step1
example : checkCertificate 16 ⟨342373,3386⟩ = true := by
  rw [finish_eq prefix1 (by decide)]
  native_decide

def a := piece 22 713389 0 1 ⟨0,0⟩
def sa := state (eval% counters a)
theorem fromZero : a = some sa := by native_decide
def b := piece 22 713389 1 1 sa
def sb := state (eval% counters b)
theorem fromOne : b = some sb := by native_decide
theorem prefix2 : Prefix 22 713389 2 sb :=
  extend (extend (first _ _) (n := 1) fromZero) (n := 1) fromOne
example : checkCertificate 22 ⟨713389,6910⟩ = true := by
  rw [finish_eq prefix2 (by decide)]
  native_decide

def three := piece 20 1047701 0 3 ⟨0,0⟩
def s3 := state (eval% counters three)
theorem step3 : three = some s3 := by native_decide
theorem prefix3 : Prefix 20 1047701 3 s3 := extend (first _ _) (n := 3) step3
example : checkCertificate 20 ⟨1047701,11436⟩ = true := by
  rw [finish_eq prefix3 (by decide)]
  native_decide

-- Check the original, unsplit evaluator independently on these same inputs.
example : checkCertificate 16 ⟨342373,3386⟩ &&
    checkCertificate 22 ⟨713389,6910⟩ &&
    checkCertificate 20 ⟨1047701,11436⟩ := by native_decide
example : one ≠ some {s1 with count := s1.count+1} := by native_decide
example : one ≠ some {s1 with limit := s1.limit+1} := by native_decide
example : finish 16 ⟨342373,3385⟩ 1 s1 = false := by native_decide
end Crossing.Replay.Tests
