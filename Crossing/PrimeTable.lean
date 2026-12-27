import Crossing.Segment

namespace Crossing

/-- This finite test is used only at the reported endpoint and to seed
    the sieve. There is no primality oracle in the prefix scan. -/
def prime (q : Nat) : Bool :=
  decide (2 ≤ q) && (List.range (Nat.sqrt q + 1)).all
    (fun m => decide (2 ≤ m → ¬m ∣ q))

def sievePrimes (top : Nat) := (List.range (Nat.sqrt top + 1)).filter prime

theorem prime_spec (q : Nat) :
    prime q = true ↔ 2 ≤ q ∧ ∀ m, 2 ≤ m → m ≤ Nat.sqrt q → ¬m ∣ q := by
  simp only [prime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.lt_succ_iff]
  exact and_congr_right fun _ => ⟨fun h m hm hl => h m hl hm, fun h m hl hm => h m hm hl⟩

private theorem le_root {n q : Nat} (h : n*n ≤ q) : n ≤ Nat.sqrt q := by
  apply Nat.le_of_not_gt
  intro hgt
  exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul hgt hgt) h) (Nat.lt_succ_sqrt _)

private theorem root_lt {q : Nat} (hq : 2 ≤ q) : Nat.sqrt q < q := by
  apply Nat.lt_of_not_ge
  intro h
  have := Nat.le_trans (Nat.mul_le_mul (Nat.le_trans hq h) h) (Nat.sqrt_le q)
  omega

private theorem factor {q : Nat} (h2 : 2 ≤ q) (h : ¬prime q = true) :
    ∃ m, 2 ≤ m ∧ m ≤ Nat.sqrt q ∧ m ∣ q := by
  apply Classical.byContradiction
  intro none
  exact h ((prime_spec q).mpr ⟨h2, fun m a b c => none ⟨m,a,b,c⟩⟩)

private theorem has_prime (q : Nat) (hq : 2 ≤ q) :
    ∃ r, prime r = true ∧ r ∣ q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases h : prime q = true
    · exact ⟨q,h,Nat.dvd_refl q⟩
    obtain ⟨m,hm,hle,hd⟩ := factor hq h
    obtain ⟨r,hr,hrm⟩ := ih m (Nat.lt_of_le_of_lt hle (root_lt hq)) hm
    exact ⟨r,hr,Nat.dvd_trans hrm hd⟩

theorem sievePrimes_cover (top : Nat) : Segment.covers (sievePrimes top) prime top := by
  have mem (r : Nat) : r ∈ sievePrimes top ↔ r ≤ Nat.sqrt top ∧ prime r = true := by
    simp [sievePrimes, Nat.lt_succ_iff]
  have minp (r : Nat) (hr : r ∈ sievePrimes top) := ((prime_spec r).mp ((mem r).mp hr).2).1
  refine ⟨fun r hr => Nat.lt_of_lt_of_le (by decide : 0 < 2) (minp r hr), ?_⟩
  intro q hq
  constructor
  · intro hp
    obtain ⟨h2,test⟩ := (prime_spec q).mp hp
    refine ⟨h2, ?_⟩
    intro r hr hd
    have hr2 := minp r hr
    obtain ⟨m,he⟩ := hd
    by_cases hm : m = 1
    · simpa [hm] using he
    have hm2 : 2 ≤ m := by
      have : m ≠ 0 := by intro h; simp [h] at he; omega
      omega
    cases Nat.le_total r m with
    | inl h =>
      have hs : r*r ≤ q := Nat.le_trans (Nat.mul_le_mul_left r h) (Nat.le_of_eq he.symm)
      exact False.elim (test r hr2 (le_root hs) ⟨m,he⟩)
    | inr h =>
      have hs : m*m ≤ q := Nat.le_trans (Nat.mul_le_mul_right m h) (Nat.le_of_eq he.symm)
      exact False.elim (test m hm2 (le_root hs) ⟨r,he.trans (Nat.mul_comm _ _)⟩)
  · rintro ⟨h2,hs⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨m,hm,hle,hd⟩ := factor h2 hn
    obtain ⟨r,hr,hrm⟩ := has_prime m hm
    have hrle : r ≤ Nat.sqrt q := Nat.le_trans (Nat.le_of_dvd (by omega) hrm) hle
    have htop := le_root (Nat.le_trans (Nat.mul_le_mul hrle hrle) (Nat.le_trans (Nat.sqrt_le q) (Nat.le_of_lt hq)))
    have heq := hs _ ((mem r).mpr ⟨htop,hr⟩) (Nat.dvd_trans hrm hd)
    have := root_lt h2
    omega

#print axioms sievePrimes_cover
end Crossing
