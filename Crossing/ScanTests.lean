import Crossing.Engine

open Crossing
-- A synthetic stream tests empty, boundary and exhausted budgets independently
-- of the real analysis. The events are 3, 6 and 9.
private def toy (a : Nat) := a != 0 && a % 3 == 0

example : scan toy (fun _ => 2) 0 ⟨0,0⟩ 0 = some ⟨0,0⟩ := by decide
example : scan toy (fun _ => 2) 0 ⟨0,0⟩ 9 = some ⟨2,2⟩ := by decide
example : scan toy (fun _ => 2) 0 ⟨0,0⟩ 10 = none := by decide
example : scan toy (fun q => q/3) 0 ⟨0,0⟩ 10 = some ⟨3,3⟩ := by decide

-- First strict excess over the constant 2 is event 9. Event 12 is also
-- above the threshold and has the right rank, but cannot be the first.
private def verify := checkWith 2 toy (fun _ => 2) (fun _ k => k > 2)
example : verify ⟨9,3⟩ = true := by decide
example : verify ⟨6,2⟩ = false := by decide
example : verify ⟨9,4⟩ = false := by decide
example : verify ⟨10,3⟩ = false := by decide
example : verify ⟨12,4⟩ = false := by decide
