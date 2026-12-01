import OMAStatements.S_mo_222365
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
Exact residual identities, invariant, corrected update and formal-series
obstruction for the explicit operator in MathOverflow 222365.
-/

noncomputable section

namespace OMA.S_mo_222365.Proof

section Operators



variable {K : Type*} [Field K]



/- The original one-step recurrence with its second parameter fixed. -/

/- The substitution performed in the question, using the fixed-point equation
at the same stage instead of the next-stage diagonal. -/

/- Elimination in the other direction, reported to work in the addendum. -/

/- The time-index-corrected substitution. -/

@[simp] theorem b_diagonal (q : K) : b q q = 0 := by
  simp [b, R2]

@[simp] theorem original_diagonal (q : K) (f : K → K) :
    original q f q = R0 q q + a q q * f q + c q q * f (2*q^2) := by
  simp [original]

/- The lost information is exactly a multiple of the old diagonal residual. -/
theorem bad_residual (q : K) (hc : c q q ≠ 0) (f : K → K) (z : K) :
    bad q f z - original q f z =
      (c z q / c q q) * (f q - original q f q) := by
  simp only [bad, original, b_diagonal, zero_mul, add_zero]
  field_simp
  ring

@[simp] theorem bad_diagonal (q : K) (hc : c q q ≠ 0) (f : K → K) :
    bad q f q = f q := by
  have h := bad_residual q hc f q
  rw [div_self hc, one_mul] at h
  linear_combination h

/- No number of iterations repairs the diagonal: the starting value is invariant. -/
theorem bad_iterate_diagonal (q : K) (hc : c q q ≠ 0) (f : K → K) (n : ℕ) :
    ((bad q)^[n] f) q = f q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', bad_diagonal q hc, ih]

theorem bad_zero_iterate (q : K) (hc : c q q ≠ 0) (n : ℕ) :
    ((bad q)^[n] (fun _ => 0)) q = 0 := bad_iterate_diagonal q hc _ n

/- The original fixed points remain fixed; the iteration itself has changed. -/
theorem original_fixed_bad (q : K) (hc : c q q ≠ 0) (f : K → K)
    (hf : original q f = f) : bad q f = f := by
  funext z
  have h := bad_residual q hc f z
  rw [hf, sub_self, mul_zero] at h
  exact sub_eq_zero.mp h

/- The opposite elimination changes the residual by a factor divisible by q. -/
theorem good_residual (q : K) (ha : 1-a q q ≠ 0) (f : K → K) (z : K) :
    good q f z - original q f z =
      (a z q / (1-a q q)) * (original q f q - f q) := by
  simp only [good, original, b_diagonal, zero_mul, add_zero]
  field_simp
  ring

/- Unlike the bad elimination, the opposite elimination retains exactly the
original fixed-point equation, including the diagonal equation. -/
theorem good_fixed_iff (q : K) (ha : 1-a q q ≠ 0) (f : K → K) :
    good q f = f ↔ original q f = f := by
  constructor
  · intro hf
    have hd := good_residual q ha f q
    rw [hf] at hd
    have hr : original q f q - f q = 0 := by
      field_simp at hd
      linear_combination -hd
    funext z
    have h := good_residual q ha f z
    rw [hf, hr, mul_zero] at h
    exact (sub_eq_zero.mp h).symm
  · intro hf
    funext z
    have h := good_residual q ha f z
    rw [hf, sub_self, mul_zero] at h
    exact sub_eq_zero.mp h

/- Keeping the next-stage diagonal makes the replacement exactly equal to the
original update, at every point and at every stage. -/
theorem repaired_eq_original (q : K) (hc : c q q ≠ 0) (f : K → K) :
    repaired q f = original q f := by
  funext z
  simp only [repaired, original, b_diagonal, zero_mul, add_zero]
  field_simp
  ring

/- Conditions excluding the finite exceptional specializations of the formal
parameter.  In particular every real 0 < q < 1/4 is allowed. -/

theorem a_diagonal (q : K) (hq : Regular q) : a q q = q/(1-2*q) := by
  dsimp [a, R1]
  field_simp [hq.2.1, hq.2.2.1]

theorem c_diagonal (q : K) (hq : Regular q) :
    c q q = -q^2 * ((1-2*q^2) / ((1-2*q)*(1-3*q^2))) := by
  have he : q-2*q ≠ 0 := by
    have : q-2*q = -q := by ring
    simpa [this] using neg_ne_zero.mpr hq.1
  have hden : (1-2*q)*(1-3*q^2) ≠ 0 := mul_ne_zero hq.2.2.1 hq.2.2.2.1
  dsimp [c, R3]
  rw [show q-2*q = -q by ring]
  field_simp [hden, hq.1]

theorem one_sub_a_diagonal (q : K) (hq : Regular q) :
    1-a q q = (1-3*q)/(1-2*q) := by
  rw [a_diagonal q hq]
  have hden : 1-2*q ≠ 0 := hq.2.2.1
  calc
    1-q/(1-2*q) = ((1-2*q)-q)/(1-2*q) := by rw [sub_div, div_self hden]
    _ = (1-3*q)/(1-2*q) := by congr 1; ring

theorem regular_c_ne_zero (q : K) (hq : Regular q) : c q q ≠ 0 := by
  rw [c_diagonal q hq]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq.1))
    (div_ne_zero hq.2.2.2.2.1 (mul_ne_zero hq.2.2.1 hq.2.2.2.1))

theorem regular_one_sub_a_ne_zero (q : K) (hq : Regular q) : 1-a q q ≠ 0 := by
  rw [one_sub_a_diagonal q hq]
  exact div_ne_zero hq.2.2.2.2.2 hq.2.2.1

theorem regular_of_small_real (q : ℝ) (hq : 0 < q) (hq' : q < 1/4) : Regular q := by
  dsimp [Regular]
  have hs : q^2 < (1/4:ℝ)^2 := by nlinarith
  refine ⟨ne_of_gt hq, ne_of_gt ?_, ne_of_gt ?_, ne_of_gt ?_, ne_of_gt ?_, ne_of_gt ?_⟩ <;> nlinarith

/- Ordinary points of the rational formula in its first variable. -/

/- Fixed point on precisely the nonsingular domain of the source's rational coefficients. -/

theorem regular_diagonal (q : K) (hq : Regular q) : RegularAt q q := by
  refine ⟨hq.2.1, ?_, ?_⟩
  · simpa only [show q-2*q = -q by ring] using neg_ne_zero.mpr hq.1
  · convert hq.2.2.2.2.1 using 1; ring

theorem original_fixed_bad_on_regular (q : K) (hq : Regular q) (f : K → K)
    (hf : FixedOnRegular original q f) : FixedOnRegular bad q f := by
  intro z hz
  have h := bad_residual q (regular_c_ne_zero q hq) f z
  rw [hf z hz, hf q (regular_diagonal q hq), sub_self, mul_zero] at h
  exact sub_eq_zero.mp h

theorem good_fixed_iff_on_regular (q : K) (hq : Regular q) (f : K → K) :
    FixedOnRegular good q f ↔ FixedOnRegular original q f := by
  have ha := regular_one_sub_a_ne_zero q hq
  constructor
  · intro hf
    have hd := good_residual q ha f q
    rw [hf q (regular_diagonal q hq)] at hd
    have hr : original q f q - f q = 0 := by
      field_simp at hd
      linear_combination -hd
    intro z hz
    have h := good_residual q ha f z
    rw [hf z hz, hr, mul_zero] at h
    exact (sub_eq_zero.mp h).symm
  · intro hf z hz
    have h := good_residual q ha f z
    rw [hf z hz, hf q (regular_diagonal q hq), sub_self, mul_zero] at h
    exact sub_eq_zero.mp h

theorem c_ratio (q z : K) (hq : Regular q) (hz : RegularAt q z) :
    c z q / c q q = -q / (z-2*q) := by
  have h2 : 1-2*q ≠ 0 := hq.2.2.1
  have h3 : 1-3*q^2 ≠ 0 := hq.2.2.2.1
  have h4 : 1-2*q^2 ≠ 0 := hq.2.2.2.2.1
  have hq0 : q ≠ 0 := hq.1
  have hz0 : z-2*q ≠ 0 := hz.2.1
  apply (div_eq_iff (regular_c_ne_zero q hq)).2
  rw [c_diagonal q hq]
  dsimp [c, R3]
  field_simp [h2, h3, hz0]

/- The nonremovable factor in the first incorrect iterate is explicit. -/
theorem bad_first (q z : K) (hq : Regular q) (hz : RegularAt q z) :
    bad q (fun _ => 0) z = R0 z q + q * R0 q q / (z-2*q) := by
  have h := bad_residual q (regular_c_ne_zero q hq) (fun _ => 0) z
  rw [c_ratio q z hq hz] at h
  simp only [original, mul_zero, add_zero, zero_sub] at h
  linear_combination h

/- Algebraic link from the actual source operator to the cleared series
obstruction used below; no surrogate recurrence is introduced. -/
theorem bad_first_cleared (q z : K) (hq : Regular q) (hz : RegularAt q z) :
    (z-2*q) * r0Denominator z q * r0Denominator q q * bad q (fun _ => 0) z =
      (z-2*q) * r0Denominator q q * r0Numerator z q +
        q * r0Denominator z q * r0Numerator q q := by
  have hd : r0Denominator z q ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq.2.2.2.1 hz.1) hz.2.2
  have he : r0Denominator q q ≠ 0 := by
    dsimp [r0Denominator]
    convert mul_ne_zero (mul_ne_zero hq.2.2.2.1 hq.2.1) hq.2.2.2.2.1 using 1; ring
  have hl : z-2*q ≠ 0 := hz.2.1
  rw [bad_first q z hq hz]
  dsimp [R0]
  field_simp

end Operators


noncomputable section Series

open MvPowerSeries




/- Clearing the denominators of the first incorrectly modified iterate.
This has no solution in the ring of formal bivariate power series. -/

theorem no_bad_first_series : ¬ ∃ f : Series, BadFirstSeries f := by
  rintro ⟨f, hf⟩
  unfold BadFirstSeries at hf
  have hz := congrArg (fun p : Series => constantCoeff (pderiv ℚ 1 p)) hf
  have hq := congrArg (fun p : Series => constantCoeff (pderiv ℚ 0 p)) hf
  simp [numerator0, denominator0, r0Numerator, r0Denominator, Q, Z, Derivation.leibniz] at hz hq
  norm_num [map_ofNat] at hz hq
  linarith

/- The factor divided out by the unsuccessful elimination, as a q-series. -/

/- The factor divided out by the successful elimination, as a q-series. -/

theorem denominator_series_orders :
    badDenominatorSeries.order = 2 ∧ goodDenominatorSeries.order = 0 := by
  have hu : PowerSeries.order
      ((1-2*PowerSeries.X^2 : PowerSeries ℚ) *
        ((1-2*PowerSeries.X)*(1-3*PowerSeries.X^2))⁻¹) = 0 := by
    apply le_antisymm (PowerSeries.order_le 0 ?_) bot_le
    norm_num [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_ofNat]
  have hv : goodDenominatorSeries.order = 0 := by
    apply le_antisymm (PowerSeries.order_le 0 ?_) bot_le
    norm_num [goodDenominatorSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_ofNat]
  refine ⟨?_, hv⟩
  simp only [badDenominatorSeries, PowerSeries.order_mul, PowerSeries.order_neg,
    PowerSeries.order_X_pow, hu, add_zero]
  norm_num

end Series


end OMA.S_mo_222365.Proof

open OMA.S_mo_222365 OMA.S_mo_222365.Proof

theorem OMA.solution : type_of% @OMA.S_mo_222365.main := by
  refine ⟨?_, regular_of_small_real, no_bad_first_series, denominator_series_orders⟩
  intro K _ q hq
  refine ⟨⟨a_diagonal q hq, one_sub_a_diagonal q hq, c_diagonal q hq⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro f z _
    exact ⟨bad_residual q (regular_c_ne_zero q hq) f z,
      good_residual q (regular_one_sub_a_ne_zero q hq) f z,
      congrFun (repaired_eq_original q (regular_c_ne_zero q hq) f) z⟩
  · intro f n
    exact bad_iterate_diagonal q (regular_c_ne_zero q hq) f n
  · intro f hf
    exact original_fixed_bad_on_regular q hq f hf
  · intro f
    exact good_fixed_iff_on_regular q hq f
  · intro z hz
    exact bad_first_cleared q z hq hz
