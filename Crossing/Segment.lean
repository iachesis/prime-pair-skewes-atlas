import Crossing.Engine

/-! An interval [lo,lo+len) includes all integers. Strike from the multiple
    at or just below lo and keep the sieving prime itself. -/
namespace Crossing.Segment

def strike (lo len r t : Nat) (a : Array Bool) : Nat → Array Bool
  | 0 => a
  | fuel+1 =>
    if t < lo+len then
      let b := if lo ≤ t ∧ t ≠ r then a.setIfInBounds (t-lo) false else a
      strike lo len r (t+r) b fuel
    else a

def survives (x r : Nat) : Prop := r ∣ x → x = r

theorem strike_spec {lo len r i : Nat} (hi : i < len) (hr : 0 < r)
    (fuel t : Nat) (a : Array Bool) (ht : r ∣ t) (hf : lo+len ≤ t+fuel) :
    (strike lo len r t a fuel)[i]? = some true ↔
      a[i]? = some true ∧ (t ≤ lo+i → survives (lo+i) r) := by
  induction fuel generalizing t a with
  | zero =>
    rw [strike]
    simp [show ¬t ≤ lo+i by omega]
  | succ fuel ih =>
    rw [strike]
    split
    · dsimp only
      rw [ih (t+r) _ (Nat.dvd_add ht (Nat.dvd_refl _)) (by omega)]
      by_cases eq : t = lo+i
      · subst t
        by_cases same : lo+i = r
        · simp [same, survives]
        · simp [same, ht, survives, Array.getElem?_setIfInBounds, show ¬lo+i+r ≤ lo+i by omega]
      · have unchanged : (if lo ≤ t ∧ t ≠ r then a.setIfInBounds (t-lo) false else a)[i]? =
            a[i]? := by
          split
          · simp [show t-lo ≠ i by omega]
          · rfl
        rw [unchanged]
        refine and_congr_right fun _ => ⟨?_, fun h hle => h (by omega)⟩
        intro h hle hd
        have := Nat.le_of_dvd (show 0 < lo+i-t by omega) (Nat.dvd_sub hd ht)
        exact h (by omega) hd
    · simp [show ¬t ≤ lo+i by omega]

def mark (lo len : Nat) (a : Array Bool) (r : Nat) : Array Bool :=
  let t := r * (lo / r)
  strike lo len r t a (lo+len-t)

theorem fold_spec {lo len i : Nat} (hi : i < len) (ps : List Nat)
    (pos : ∀ r ∈ ps, 0 < r) (a : Array Bool) :
    (ps.foldl (mark lo len) a)[i]? = some true ↔
      a[i]? = some true ∧ ∀ r ∈ ps, survives (lo+i) r := by
  induction ps generalizing a with
  | nil => simp
  | cons r ps ih =>
    have h := Nat.mul_div_le lo r
    rw [List.foldl_cons, ih (fun q hq => pos q (by simp [hq]))]
    unfold mark
    rw [strike_spec hi (pos r (by simp)) _ _ _ (Nat.dvd_mul_right _ _) (by omega)]
    simp [show r*(lo/r) ≤ lo+i by omega, and_assoc]

def flags (ps : List Nat) (lo len : Nat) : Array Bool :=
  ps.foldl (mark lo len) (Array.replicate len true)

theorem flags_spec {lo len i : Nat} (hi : i < len) (ps : List Nat)
    (pos : ∀ r ∈ ps, 0 < r) :
    (flags ps lo len)[i]? = some true ↔ ∀ r ∈ ps, survives (lo+i) r := by
  unfold flags
  rw [fold_spec hi ps pos]
  simp [hi]

#print axioms flags_spec

def lookup (a : Array Bool) (lo q : Nat) : Bool :=
  decide (2 ≤ q) && a[q-lo]? == some true

def localEvent (a : Array Bool) (lo d q : Nat) : Bool :=
  lookup a lo q && lookup a lo (q+d)

def covers (ps : List Nat) (prime : Nat → Bool) (top : Nat) : Prop :=
  (∀ r ∈ ps, 0 < r) ∧ ∀ q < top, prime q = true ↔
    2 ≤ q ∧ ∀ r ∈ ps, survives q r

theorem lookup_eq {ps : List Nat} {prime : Nat → Bool} {top lo len q : Nat}
    (h : covers ps prime top) (upper : lo+len ≤ top) (low : lo ≤ q) (high : q < lo+len) :
    lookup (flags ps lo len) lo q = prime q := by
  apply Bool.eq_iff_iff.mpr
  simp only [lookup, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    flags_spec (show q-lo < len by omega) ps h.1, Nat.add_sub_of_le low, h.2 q (by omega)]

def pairs (prime : Nat → Bool) (d q : Nat) := prime q && prime (q+d)

theorem local_eq {ps : List Nat} {prime : Nat → Bool} {top lo width d q : Nat}
    (h : covers ps prime top) (upper : lo+width+d ≤ top)
    (low : lo ≤ q) (high : q < lo+width) :
    localEvent (flags ps lo (width+d)) lo d q = pairs prime d q := by
  unfold localEvent pairs
  rw [lookup_eq h (by omega) low (by omega), lookup_eq h (by omega) (by omega) (by omega)]

theorem scan_chunk (e f : Nat → Bool) (b : Nat → Nat) (lo width rest : Nat) (s : State)
    (eq : ∀ q, lo ≤ q → q < lo+width → e q = f q) :
    scan f b lo s (width+rest) =
      (scan e b lo s width).bind (fun t => scan f b (lo+width) t rest) := by
  induction width generalizing lo s with
  | zero => simp [scan]
  | succ width ih =>
    have next : ∀ q, lo+1 ≤ q → q < lo+1+width → e q = f q :=
      fun q hq hlt => eq q (by omega) (by omega)
    rw [Nat.succ_add, scan, scan, eq lo (by omega) (by omega),
        show lo+width.succ = lo+1+width by omega]
    cases f lo <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ih _ _ next
    · cases visit b lo s with
      | none => rfl
      | some u => exact ih _ _ next

/-- Fuel bounds the number of chunks. A short final chunk owns all lower
    members up to but excluding the claimed endpoint. -/
def blocks (ps : List Nat) (d span : Nat) (b : Nat → Nat) (lo n : Nat)
    (s : State) : Nat → Option State
  | 0 => if n = 0 then some s else none
  | fuel+1 =>
    if n = 0 then some s else
    let width := min span n
    match scan (localEvent (flags ps lo (width+d)) lo d) b lo s width with
    | none => none
    | some t => blocks ps d span b (lo+width) (n-width) t fuel

theorem blocks_sound {ps : List Nat} {prime : Nat → Bool} {top : Nat}
    (h : covers ps prime top) (d span : Nat) (b : Nat → Nat) (lo n : Nat)
    (s t : State) (fuel : Nat) (bound : lo+n+d ≤ top)
    (ok : blocks ps d span b lo n s fuel = some t) :
    scan (pairs prime d) b lo s n = some t := by
  induction fuel generalizing lo n s with
  | zero =>
    by_cases hz : n = 0
    · subst n
      simpa [blocks, scan] using ok
    · simp [blocks, hz] at ok
  | succ fuel ih =>
    by_cases hz : n = 0
    · subst n
      simpa [blocks, scan] using ok
    let width := min span n
    have hw : width ≤ n := Nat.min_le_right _ _
    have eq := scan_chunk (localEvent (flags ps lo (width+d)) lo d) (pairs prime d) b lo width
      (n-width) s (fun _ hq hlt => local_eq h (by omega) hq hlt)
    rw [show width+(n-width) = n by omega] at eq
    rw [eq]
    simp only [blocks, hz, ↓reduceIte] at ok
    cases hs : scan (localEvent (flags ps lo (width+d)) lo d) b lo s width with
    | none => simp [width] at hs; simp [hs] at ok
    | some u =>
      apply ih (lo+width) (n-width) u (by omega)
      simp only [width] at hs
      simpa [hs, width] using ok

#print axioms blocks_sound
end Crossing.Segment

namespace Crossing.Segment
def check (ps : List Nat) (prime : Nat → Bool) (span d : Nat)
    (b : Nat → Nat) (above : Nat → Nat → Bool) (c : Certificate) : Bool :=
  decide (2 ≤ d ∧ d % 2 = 0) && pairs prime d c.p &&
    above c.p c.count &&
    match blocks ps d span b 0 c.p ⟨0,0⟩ c.p with
    | none => false
    | some s => decide (c.count = s.count + 1)

theorem check_refines {ps : List Nat} {prime : Nat → Bool} {span d : Nat}
    {b : Nat → Nat} {above : Nat → Nat → Bool} {c : Certificate}
    (h : covers ps prime (c.p+d))
    (ok : check ps prime span d b above c = true) :
    checkWith d (pairs prime d) b above c = true := by
  simp only [check, Bool.and_eq_true] at ok
  simp only [checkWith, Bool.and_eq_true]
  refine ⟨ok.1, ?_⟩
  have hv := ok.2
  cases hs : blocks ps d span b 0 c.p ⟨0,0⟩ c.p with
  | none => simp [hs] at hv
  | some u =>
    rw [blocks_sound h _ _ _ _ _ _ _ _ (by omega) hs]
    simpa [hs] using hv

#print axioms check_refines
end Crossing.Segment
