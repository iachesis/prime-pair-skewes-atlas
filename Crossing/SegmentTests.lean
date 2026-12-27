import Crossing.Segment

open Crossing Crossing.Segment

set_option maxRecDepth 6000
-- Overlapping blocks for gap 8 pairs (3,11), (5,13), (11,19), (23,31).
-- Both primes can be in different blocks. Multiple 25 must be struck.
private def small : Nat → Bool := fun q =>
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47].contains q

private def demo (w : Nat) (k : Nat) :=
  check [2,3,5,7] small w 8 (fun _ => 3) (fun q _ => q == 23) ⟨23,k⟩

example : demo 1 4 = true := by decide
example : demo 3 4 = true := by decide
example : demo 8 4 = true := by decide
example : demo 11 4 = true := by decide
example : demo 32 4 = true := by decide
example : demo 0 4 = false := by decide
example : demo 11 5 = false := by decide
example : (flags [2,3,5] 23 5).toList = [true,false,false,false,false] := by decide
example : (flags [2,3,5] 2 6).toList = [true,true,false,true,false,true] := by decide
