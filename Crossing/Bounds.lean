import Gap6.C6Golden
import Gap6.Li2PointDyadic
import Gap6.RealCutoff

/- The four closed residual-product equalities are used once, independently
   of the gap. The rational multiplier includes each odd prime just once. -/
namespace Crossing
open Gap6

def numerator (d : ℕ) := ∏ r ∈ oddPrimeDivisors d, (r - 1)
def denominator (d : ℕ) := ∏ r ∈ oddPrimeDivisors d, (r - 2)

private theorem divisor_gt_two {d r : ℕ} (h : r ∈ oddPrimeDivisors d) : 2 < r :=
  (Finset.mem_filter.mp h).2.1

theorem denominator_pos (d : ℕ) : 0 < denominator d :=
  Finset.prod_pos fun _ h => Nat.sub_pos_of_lt (divisor_gt_two h)

theorem factorization (d : ℕ) :
    C d = 2 * Ctp * ((numerator d : ℝ) / denominator d) := by
  unfold C numerator denominator
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro r hr
  have h := divisor_gt_two hr
  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r)]
  norm_num

theorem positive (d : ℕ) : 0 < C d := by
  rw [factorization]
  have hn : 0 < numerator d :=
    Finset.prod_pos fun r h => Nat.sub_pos_of_lt (lt_trans (by decide) (divisor_gt_two h))
  have hd := denominator_pos d
  have := Ctp_pos
  positivity

def twiceTwin : PositiveDyadic :=
  ⟨2903422370949 * 2^87, 2903422370950 * 2^87⟩

theorem twiceTwin_sound : twiceTwin.Sound (2 * Ctp) := by
  have h := C_six_bounds
  rw [C_six] at h
  norm_num [twiceTwin, PositiveDyadic.Sound, residualScale, residualBits] at *
  constructor <;> linarith

def coefficient (d : ℕ) : PositiveDyadic :=
  positiveDyadicMul twiceTwin (positiveDyadicDiv
    (positiveDyadicFromNat (numerator d)) (positiveDyadicFromNat (denominator d)))

theorem coefficient_sound (d : ℕ) : (coefficient d).Sound (C d) := by
  rw [factorization]
  exact positiveDyadicMul_sound twiceTwin_sound (positiveDyadicDiv_sound
    (positiveDyadicFromNat_sound _) (positiveDyadicFromNat_sound _)
    (Nat.mul_pos (denominator_pos d) residualScale_pos) (by exact_mod_cast denominator_pos d))

/-- Floor of a lower bound. A zero fallback is always safe at x ≥ 2. -/
def budget (c : PositiveDyadic) (x : ℕ) : ℕ :=
  if 0 < (logNatPositiveDyadic 2 41).lo ∧ 0 < (logNatPositiveDyadic x 41).lo then
    (positiveDyadicMul c (li2PointDyadicBase x 120)).lo / residualScale
  else 0

theorem budget_le {x d : ℕ} (hx : 2 ≤ x) :
    (budget (coefficient d) x : ℝ) ≤ C d * li2 x := by
  unfold budget
  split
  · next h =>
    have b := li2PointDyadic_lower (N := 120) hx h.1 h.2
    have s := (coefficient_sound d).1
    have hs : (0 : ℝ) < residualScale := by exact_mod_cast residualScale_pos
    have hmul := mul_le_mul s b (div_nonneg (Nat.cast_nonneg _) hs.le) (positive d).le
    apply le_trans (residualNatDivCastLe _ _ residualScale_pos)
    apply le_trans _ hmul
    unfold positiveDyadicMul
    apply le_trans (div_le_div_of_nonneg_right
      (residualNatDivCastLe _ _ residualScale_pos) hs.le)
    rw [Nat.cast_mul]
    exact le_of_eq (by ring)
  · rw [Nat.cast_zero]
    exact mul_nonneg (positive d).le (li2_nonneg (by exact_mod_cast hx))

/-- The integrated exponential series tail is bounded above using log x ≤ 30.
    Failure of the cap test is rejection, without a conclusion about the sign. -/
def above (c : PositiveDyadic) (x k : ℕ) : Bool :=
  let base := li2PointDyadicBase x 120
  let f := Nat.factorial 122
  decide (2 ≤ x ∧ 0 < (logNatPositiveDyadic 2 41).lo ∧
    0 < (logNatPositiveDyadic x 41).lo ∧
    (logNatPositiveDyadic x 41).hi ≤ 30 * residualScale ∧
    c.hi * (base.hi * f + 30^121 * x * residualScale) <
      k * residualScale * residualScale * f)

private theorem upper_algebra (c b t s f k : ℝ) (hs : 0 < s) (hf : 0 < f)
    (h : c * (b * f + t * s) < k * s * s * f) :
    c / s * (b / s + t / f) < k := by
  field_simp
  linarith

theorem above_sound {d x k : ℕ} (h : above (coefficient d) x k = true) :
    C d * li2 x < k := by
  unfold above at h
  obtain ⟨hx,ha,hb,hlog,hn⟩ := of_decide_eq_true h
  have hs : (0 : ℝ) < residualScale := by exact_mod_cast residualScale_pos
  have hcap : Real.log x ≤ (30 : ℝ) := by
    apply le_trans (logNatPositiveDyadic_sound (x := x) (N := 41) (by omega)).2
    exact (div_le_iff₀ hs).2 (by exact_mod_cast hlog)
  have hbnd := li2PointDyadic_upper_of_log_cap (N := 120) hx ha hb (by norm_num) hcap
  have hli := li2_nonneg (x := x) (by exact_mod_cast hx)
  apply lt_of_le_of_lt (mul_le_mul (coefficient_sound d).2 hbnd hli
    ((positive d).le.trans (coefficient_sound d).2))
  apply upper_algebra _ _ _ _ _ _ hs (by exact_mod_cast Nat.factorial_pos 122)
  exact_mod_cast hn

end Crossing
