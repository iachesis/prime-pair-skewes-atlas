import Crossing.Scan

namespace Crossing

structure Certificate where
  p : Nat
  count : Nat
  deriving Repr

def checkWith (d : Nat) (event : Nat → Bool) (budget : Nat → Nat)
    (above : Nat → Nat → Bool) (cert : Certificate) : Bool :=
  decide (2 ≤ d ∧ d % 2 = 0) && event cert.p &&
    above cert.p cert.count &&
    match scan event budget 0 ⟨0,0⟩ cert.p with
    | none => false
    | some s => decide (cert.count = s.count + 1)

/-- The engine knows only a stream of Boolean events, a cumulative rank
    and two sound numerical comparisons. The specialization must discharge
    every hypothesis against the mathematical definitions. -/
theorem checkWith_sound (d : Nat) (event : Nat → Bool) (budget : Nat → Nat)
    (above : Nat → Nat → Bool) (cert : Certificate)
    (rank : Nat → Nat) (safe : Nat → Nat → Prop)
    (init : rank 0 = 0)
    (step : ∀ q, rank (q+1) = if event q then rank q + 1 else rank q)
    (zero : ∀ q, event q = true → safe q 0)
    (down : ∀ q j k, j ≤ k → safe q k → safe q j)
    (lower : ∀ q r, event q = true → q ≤ r → event r = true → safe r (budget q))
    (upper : ∀ q k, above q k = true → ¬safe q k)
    (h : checkWith d event budget above cert = true) :
    event cert.p = true ∧ rank (cert.p+1) = cert.count ∧
    ¬safe cert.p cert.count ∧
    ∀ q, q < cert.p → event q = true → safe q (rank (q+1)) := by
  simp only [checkWith, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, he⟩, habove⟩, hscan⟩ := h
  cases hs : scan event budget 0 ⟨0,0⟩ cert.p with
  | none => simp [hs] at hscan
  | some s =>
    have hk : cert.count = s.count + 1 := by simpa [hs] using hscan
    have hinit : Valid event rank safe 0 ⟨0,0⟩ :=
      ⟨init.symm, fun q hq => by omega, fun q _ => zero q⟩
    have v := scan_valid _ _ _ _ step down lower hinit hs
    rw [Nat.zero_add] at v
    refine ⟨he, ?_, upper _ _ habove, v.2.1⟩
    rw [step, if_pos he, hk, v.1]

#print axioms checkWith_sound
end Crossing
