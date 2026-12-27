import Crossing.Finite
import Crossing.Bounds

namespace Crossing
open Gap6

def checkCertificate (d : ℕ) (cert : Certificate) : Bool :=
  let c := coefficient d
  Segment.check (sievePrimes (cert.p+d)) prime 262144 d (budget c) (above c) cert

private theorem event_iff (d q : ℕ) : Segment.pairs prime d q = true ↔ Pair d q := by
  simp only [Segment.pairs, Bool.and_eq_true, prime_spec, Pair, Nat.prime_def_le_sqrt]

private theorem rank_eq (d q : ℕ) : rankLT d q = pairCountLT d q := by
  induction q with
  | zero => simp [rankLT, pairCountLT]
  | succ q ih =>
    rw [rankLT, ih]
    simp only [event_iff]
    unfold pairCountLT
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hp : Pair d q <;> simp [hp]

private theorem covered_le {d q k : ℕ} (hp : Pair d q)
    (h : covered d (budget (coefficient d)) q k) : (k : ℝ) ≤ C d * li2 q := by
  rcases h with hz | ⟨a,ha,he,hk⟩
  · rw [hz, Nat.cast_zero]
    exact mul_nonneg (positive d).le (li2_nonneg (by exact_mod_cast hp.1.two_le))
  · have hp' := (event_iff d a).mp he
    have h2 : (2 : ℝ) ≤ a := by exact_mod_cast hp'.1.two_le
    have hle : (a : ℝ) ≤ q := by exact_mod_cast ha
    exact (Nat.cast_le.mpr hk).trans ((budget_le (d := d) hp'.1.two_le).trans
      (mul_le_mul_of_nonneg_left (li2_monotoneOn h2 (h2.trans hle) hle) (positive d).le))

theorem checkCertificate_sound (d : ℕ) (cert : Certificate)
    (h : checkCertificate d cert = true) :
    FirstCrossingWithCount d cert.p cert.count ∧ IsFirstRealCrossing d cert.p := by
  obtain ⟨_,he,hcount,hpos,hprior⟩ := finite_sound d 262144
    (budget (coefficient d)) (above (coefficient d)) cert h
  rw [rank_eq] at hcount
  change pairCount d cert.p = cert.count at hcount
  have hf : IsFirstCrossing d cert.p := by
    refine ⟨(event_iff d cert.p).mp he, ?_, ?_⟩
    · unfold D
      rw [hcount]
      exact sub_pos.mpr (above_sound hpos)
    · intro q hq hpair
      have hbudget := hprior q hq ((event_iff d q).mpr hpair)
      rw [rank_eq] at hbudget
      exact sub_nonpos.mpr (covered_le hpair hbudget)
  exact ⟨⟨hf,hcount⟩, hf.toIsFirstRealCrossing (positive d)⟩

#print axioms checkCertificate_sound
end Crossing
