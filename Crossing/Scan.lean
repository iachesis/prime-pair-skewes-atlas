import Init

/-! A successful scan counts events in [a,a+n). The second counter is a
    reusable integer bound, valid at all subsequent events. No floats. -/
namespace Crossing

structure State where
  count : Nat
  limit : Nat
  deriving Repr, BEq, DecidableEq

def visit (budget : Nat → Nat) (q : Nat) (s : State) : Option State :=
  if s.count < s.limit then some ⟨s.count + 1, s.limit⟩
  else
    let m := budget q
    if s.count < m then some ⟨s.count + 1, m⟩ else none

def scan (event : Nat → Bool) (budget : Nat → Nat) (a : Nat) (s : State) :
    Nat → Option State
  | 0 => some s
  | n + 1 =>
    if event a then
      match visit budget a s with
      | none => none
      | some t => scan event budget (a + 1) t n
    else scan event budget (a + 1) s n

variable (event : Nat → Bool) (rank : Nat → Nat) (safe : Nat → Nat → Prop)

def Valid (a : Nat) (s : State) : Prop :=
  s.count = rank a ∧
  (∀ q, q < a → event q = true → safe q (rank (q+1))) ∧
  (∀ q, a ≤ q → event q = true → safe q s.limit)

theorem scan_valid (budget : Nat → Nat)
    (step : ∀ q, rank (q+1) = if event q then rank q + 1 else rank q)
    (down : ∀ q j k, j ≤ k → safe q k → safe q j)
    (lower : ∀ q r, event q = true → q ≤ r → event r = true → safe r (budget q))
    {a n : Nat} {s t : State} (hs : Valid event rank safe a s)
    (h : scan event budget a s n = some t) : Valid event rank safe (a+n) t := by
  induction n generalizing a s with
  | zero =>
    simp only [scan, Option.some.injEq] at h
    exact h ▸ hs
  | succ n ih =>
    obtain ⟨hc, hpast, hlim⟩ := hs
    rw [show a + (n+1) = (a+1)+n by omega]
    have hr := step a
    cases he : event a with
    | false =>
      simp only [scan, he, Bool.false_eq_true, ↓reduceIte] at h hr
      apply ih _ h
      refine ⟨hc.trans hr.symm, ?_, fun q hq => hlim q (by omega)⟩
      intro q hq eq
      have : q ≠ a := by intro e; subst q; simp [he] at eq
      exact hpast q (by omega) eq
    | true =>
      simp only [scan, he, ↓reduceIte] at h hr
      cases hv : visit budget a s with
      | none => simp [hv] at h
      | some u =>
        rw [hv] at h
        have hu : u.count = s.count + 1 ∧ u.count ≤ u.limit ∧
            (∀ q, a ≤ q → event q = true → safe q u.limit) := by
          unfold visit at hv
          split at hv
          · next hlt =>
            cases hv
            exact ⟨rfl, hlt, hlim⟩
          · dsimp only at hv
            split at hv
            · next hlt =>
              cases hv
              exact ⟨rfl, hlt, fun q => lower a q he⟩
            · contradiction
        have hcount : u.count = rank (a+1) := by rw [hu.1, hc, hr]
        apply ih (s := u) _ h
        refine ⟨hcount, ?_, fun q hq => hu.2.2 q (by omega)⟩
        intro q hq eq
        by_cases e : q = a
        · subst q
          exact down _ _ _ (hcount ▸ hu.2.1) (hu.2.2 a (Nat.le_refl a) he)
        · exact hpast q (by omega) eq

#print axioms scan_valid
end Crossing
