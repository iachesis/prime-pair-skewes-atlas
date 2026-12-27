import Crossing.PrimeTable

/-! The exact discrete conclusion without any real-analysis assumptions.
    Each earlier rank is covered by a lower test at a weakly earlier pair.
    The two arithmetic tests themselves are parameters. -/
namespace Crossing
open Segment

def rankLT (d : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => if pairs prime d q then rankLT d q + 1 else rankLT d q

def covered (d : Nat) (b : Nat → Nat) (q k : Nat) : Prop :=
  k = 0 ∨ ∃ a, a ≤ q ∧ pairs prime d a = true ∧ k ≤ b a

theorem finite_sound (d span : Nat) (b : Nat → Nat) (upper : Nat → Nat → Bool)
    (c : Certificate) (ok : check (sievePrimes (c.p+d)) prime span d b upper c = true) :
    (2 ≤ d ∧ d % 2 = 0) ∧ pairs prime d c.p = true ∧
    rankLT d (c.p+1) = c.count ∧ upper c.p c.count = true ∧
    ∀ q, q < c.p → pairs prime d q = true → covered d b q (rankLT d (q+1)) := by
  have h := check_refines (sievePrimes_cover _) ok
  simp only [checkWith, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd,he⟩,hu⟩,hs⟩ := h
  cases eq : scan (pairs prime d) b 0 ⟨0,0⟩ c.p with
  | none => simp [eq] at hs
  | some s =>
    have hc : c.count = s.count + 1 := by simpa [eq] using hs
    have h0 : Valid (pairs prime d) (rankLT d) (covered d b) 0 ⟨0,0⟩ :=
      ⟨rfl, fun q hq => by omega, fun _ _ _ => Or.inl rfl⟩
    have down : ∀ q j k, j ≤ k → covered d b q k → covered d b q j := by
      rintro q j k hj (hz|⟨a,ha,hp,hk⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨a,ha,hp,Nat.le_trans hj hk⟩
    have v := scan_valid _ _ _ b (fun q => by rw [rankLT]) down
      (fun q _ hq hle _ => Or.inr ⟨q,hle,hq,Nat.le_refl _⟩) h0 eq
    rw [Nat.zero_add] at v
    refine ⟨hd,he,?_,hu,v.2.1⟩
    rw [rankLT, if_pos he, hc, v.1]

#print axioms finite_sound
end Crossing
