import Crossing
import Mathlib.Tactic.Eval

namespace Crossing.Replay
open Segment

/-- Consuming k whole blocks leaves the rest of the interval and exactly
    the remaining fuel. The suffix can end inside its last block. -/
theorem join (ps : List Nat) (d : Nat) (b : Nat → Nat)
    (k lo rest fuel : Nat) (s t : State)
    (h : blocks ps d 262144 b lo (k * 262144) s k = some t) :
    blocks ps d 262144 b lo (k * 262144 + rest) s (k + fuel) =
      blocks ps d 262144 b (lo + k * 262144) rest t fuel := by
  induction k generalizing lo s with
  | zero =>
    simp [blocks] at h
    subst t
    simp
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_mul]
    rw [Nat.succ_mul] at h
    have m : min 262144 (k * 262144 + 262144) = 262144 := min_eq_left (by omega)
    have r : min 262144 (k * 262144 + 262144 + rest) = 262144 := min_eq_left (by omega)
    rw [blocks, if_neg (by omega)] at h
    rw [blocks, if_neg (by omega)]
    simp only [m, r, Nat.add_sub_cancel,
      show k * 262144 + 262144 + rest - 262144 = k * 262144 + rest by omega] at h ⊢
    cases he : scan (localEvent (flags ps lo (262144 + d)) lo d) b lo s 262144 with
    | none => simp [he] at h
    | some u =>
      simp only [he] at h ⊢
      rw [show lo + (k * 262144 + 262144) = lo + 262144 + k * 262144 by omega]
      exact ih (lo + 262144) u h

def piece (d p start size : Nat) (s : State) : Option State :=
  blocks (sievePrimes (p+d)) d 262144 (budget (coefficient d))
    (start * 262144) (size * 262144) s size

def Prefix (d p k : Nat) (t : State) : Prop :=
  piece d p 0 k ⟨0,0⟩ = some t

theorem first (d p : Nat) : Prefix d p 0 ⟨0,0⟩ := by rfl

theorem extend {d p k n : Nat} {s t : State} (a : Prefix d p k s)
    (b : piece d p k n s = some t) : Prefix d p (k+n) t := by
  unfold Prefix piece at a ⊢
  unfold piece at b
  rw [Nat.add_mul, join _ _ _ k _ _ _ _ _ a, Nat.zero_mul, Nat.zero_add]
  exact b

/-- Only the two components of a proposed witness are reified by eval%.
    Even the fallback must satisfy the subsequent exact transition check. -/
def counters : Option State → Nat × Nat
  | some s => (s.count, s.limit)
  | none => (0, 0)

def state (v : Nat × Nat) : State := ⟨v.1, v.2⟩

def finish (d : Nat) (c : Certificate) (k : Nat) (s : State) : Bool :=
  let a := coefficient d
  decide (2 ≤ d ∧ d % 2 = 0) && pairs prime d c.p && above a c.p c.count &&
    match blocks (sievePrimes (c.p+d)) d 262144 (budget a) (k * 262144)
        (c.p - k * 262144) s (c.p - k) with
    | none => false
    | some u => decide (c.count = u.count + 1)

theorem finish_eq {d k : Nat} {c : Certificate} {s : State}
    (prefixOk : Prefix d c.p k s) (bound : k * 262144 ≤ c.p) :
    checkCertificate d c = finish d c k s := by
  unfold Prefix piece at prefixOk
  have eq := join _ _ _ k _ (c.p - k * 262144) (c.p - k) _ _ prefixOk
  rw [Nat.add_sub_of_le bound, Nat.add_sub_of_le (by omega : k ≤ c.p),
      Nat.zero_mul, Nat.zero_add] at eq
  unfold checkCertificate Segment.check finish
  dsimp only
  rw [eq]
  cases blocks (sievePrimes (c.p+d)) d 262144 (budget (coefficient d))
    (k * 262144) (c.p - k * 262144) s (c.p - k) <;> rfl

#print axioms join
#print axioms extend
#print axioms finish_eq
end Crossing.Replay
