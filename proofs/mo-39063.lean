import OMAStatements.S_mo_39063
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Prod

/-! Complete proof of the literal registered statement for MathOverflow 39063.
All matrix, energy, gap, elimination, rate, and existence bridges are proved below. -/

noncomputable section

section Rotation

namespace OMA.S_mo_39063

private theorem exists_rotation_pos (d r : ℝ) (hd : 0 < d) (hr : 0 ≤ r) :
    ∃ c t : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ t ∧ t ≤ c ∧
      c ^ 2 + t ^ 2 = 1 ∧ d * c * t = r * (c ^ 2 - t ^ 2) ∧ t ≤ r / d := by
  let l := Real.sqrt (d ^ 2 + 4 * r ^ 2)
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have hl2 : l ^ 2 = d ^ 2 + 4 * r ^ 2 := by
    dsimp [l]
    exact Real.sq_sqrt (by positivity)
  have hden : 0 < d + l := by positivity
  have hrl : 2 * r ≤ l := by nlinarith [sq_nonneg d]
  let u := 2 * r / (d + l)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    apply (div_le_one hden).2
    linarith
  have hueq : d * u = r * (1 - u ^ 2) := by
    dsimp [u]
    field_simp
    nlinarith [congrArg (fun x : ℝ => r * x) hl2]
  let c := 1 / Real.sqrt (1 + u ^ 2)
  have hspos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs2 : (Real.sqrt (1 + u ^ 2)) ^ 2 = 1 + u ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]
    apply (div_le_one hspos).2
    nlinarith [sq_nonneg u, Real.sqrt_nonneg (1 + u ^ 2)]
  have hcnorm : c ^ 2 * (1 + u ^ 2) = 1 := by
    dsimp [c]
    rw [div_pow, one_pow, hs2]
    exact div_mul_cancel₀ _ (by positivity)
  have hnorm : c ^ 2 + (u * c) ^ 2 = 1 := by nlinarith [hcnorm]
  have hrot : d * c * (u * c) = r * (c ^ 2 - (u * c) ^ 2) := by
    nlinarith [congrArg (fun x : ℝ => x * c ^ 2) hueq]
  have hbound : u * c ≤ r / d := by
    apply (le_div_iff₀ hd).2
    have hsq : c ^ 2 - (u * c) ^ 2 ≤ c := by nlinarith [sq_nonneg (u * c)]
    have hupper := mul_le_mul_of_nonneg_left hsq hr
    have hmul : c * ((u * c) * d) ≤ c * r := by nlinarith [hrot]
    exact (mul_le_mul_iff_right₀ hc).mp (by simpa only [mul_comm] using hmul)
  exact ⟨c, u * c, hc, hc1, mul_nonneg hu0 hc.le,
    by nlinarith, hnorm, hrot, hbound⟩

/-- A small real Jacobi rotation for a nonzero diagonal difference. -/
theorem exists_real_rotation (d r : ℝ) (hd : d ≠ 0) (hr : 0 ≤ r) :
    ∃ c t : ℝ, 0 < c ∧ c ≤ 1 ∧ |t| ≤ c ∧
      c ^ 2 + t ^ 2 = 1 ∧ d * c * t = r * (c ^ 2 - t ^ 2) ∧
      |t| ≤ r / |d| := by
  rcases lt_or_gt_of_ne hd with hd | hd
  · obtain ⟨c, t, hc, hc1, ht0, htc, hnorm, hrot, hbound⟩ :=
      exists_rotation_pos (-d) r (by linarith) hr
    refine ⟨c, -t, hc, hc1, ?_, ?_, ?_, ?_⟩
    · simpa [abs_of_nonneg ht0] using htc
    · nlinarith [hnorm]
    · nlinarith [hrot]
    · simpa [abs_of_nonneg ht0, abs_of_neg hd] using hbound
  · obtain ⟨c, t, hc, hc1, ht0, htc, hnorm, hrot, hbound⟩ :=
      exists_rotation_pos d r hd hr
    exact ⟨c, t, hc, hc1, by simpa [abs_of_nonneg ht0] using htc,
      hnorm, hrot, by simpa [abs_of_nonneg ht0, abs_of_pos hd] using hbound⟩

/-- Parameters of the standard small-angle complex Jacobi rotation.
The off-diagonal entry of the conjugated Hermitian two-by-two block vanishes,
and the sine is bounded by the pivot divided by the diagonal gap. -/
theorem exists_complex_rotation (a b : ℝ) (z : ℂ) (hab : a ≠ b) :
    ∃ c : ℝ, ∃ s : ℂ, 0 < c ∧ c ≤ 1 ∧ ‖s‖ ≤ c ∧
      c ^ 2 + ‖s‖ ^ 2 = 1 ∧
      ((a - b : ℝ) : ℂ) * c * s + z * (c : ℂ) ^ 2 - star z * s ^ 2 = 0 ∧
      ‖s‖ ≤ ‖z‖ / |b - a| := by
  by_cases hz : z = 0
  · subst z
    exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by simp⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨c, t, hc, hc1, htc, hnorm, hrot, hbound⟩ :=
    exists_real_rotation (b - a) ‖z‖ (sub_ne_zero.mpr hab.symm) (norm_nonneg z)
  let s : ℂ := (t : ℂ) * z / (‖z‖ : ℂ)
  have hs : ‖s‖ = |t| := by
    dsimp [s]
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real]
    simp [hr.ne']
  have hz2 : star z * z = (‖z‖ : ℂ) ^ 2 := by
    exact Complex.conj_mul' z
  have hrotC : ((b - a : ℝ) : ℂ) * c * t =
      (‖z‖ : ℂ) * ((c : ℂ) ^ 2 - (t : ℂ) ^ 2) := by
    exact_mod_cast hrot
  have hzcast : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨c, s, hc, hc1, by simpa [hs] using htc, ?_, ?_, ?_⟩
  · simpa [hs, sq_abs] using hnorm
  · dsimp [s]
    field_simp
    push_cast at hrotC ⊢
    simp only [Complex.star_def] at hz2 ⊢
    linear_combination -z * (‖z‖ : ℂ) * hrotC - z * (t : ℂ) ^ 2 * hz2
  · simpa [hs] using hbound

/-- A standard small-angle annihilating rotation exists also when the two
diagonal entries coincide; no division by a diagonal gap is asserted here. -/
theorem exists_complex_rotation_unconditional (a b : ℝ) (z : ℂ) :
    ∃ c : ℝ, ∃ s : ℂ, 0 < c ∧ c ≤ 1 ∧ ‖s‖ ≤ c ∧
      c ^ 2 + ‖s‖ ^ 2 = 1 ∧
      ((a - b : ℝ) : ℂ) * c * s + z * (c : ℂ) ^ 2 - star z * s ^ 2 = 0 := by
  by_cases hab : a ≠ b
  · obtain ⟨c, s, hc, hc1, hsc, hnorm, hzero, _⟩ := exists_complex_rotation a b z hab
    exact ⟨c, s, hc, hc1, hsc, hnorm, hzero⟩
  have hab' : a = b := not_ne_iff.mp hab
  subst b
  by_cases hz : z = 0
  · subst z
    exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let c : ℝ := 1 / Real.sqrt 2
  let s : ℂ := (c : ℂ) * z / (‖z‖ : ℂ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]
    apply (div_le_one (Real.sqrt_pos.2 (by norm_num))).2
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  have hc2 : c ^ 2 = 1 / 2 := by
    dsimp [c]
    norm_num [div_pow, Real.sq_sqrt]
  have hs : ‖s‖ = c := by
    dsimp [s]
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real]
    simp [hr.ne', abs_of_pos hc]
  have hzcast : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz2 : star z * z = (‖z‖ : ℂ) ^ 2 := Complex.conj_mul' z
  refine ⟨c, s, hc, hc1, by rw [hs], ?_, ?_⟩
  · rw [hs, hc2]
    norm_num
  · simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add]
    dsimp [s]
    field_simp
    simp only [Complex.star_def] at hz2 ⊢
    linear_combination -z * (c : ℂ) ^ 2 * hz2

/-- Every annihilating small-angle complex rotation satisfies the same sine
bound, regardless of which valid rotation was selected. -/
theorem sine_le_pivot_div_gap (a b c : ℝ) (z s : ℂ)
    (hab : a ≠ b) (hc : 0 < c) (hc1 : c ≤ 1) (hsc : ‖s‖ ≤ c)
    (hkill : ((a - b : ℝ) : ℂ) * c * s + z * (c : ℂ) ^ 2 - star z * s ^ 2 = 0) :
    ‖s‖ ≤ ‖z‖ / |b - a| := by
  have hreal : (b - a) * c * ‖s‖ ^ 2 =
      (z * star s).re * (c ^ 2 - ‖s‖ ^ 2) := by
    have h := congrArg Complex.re
      (congrArg (fun w : ℂ => w * star s) hkill)
    simp [Complex.mul_re, Complex.mul_im, pow_two] at h
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith only [h]
  have hgap : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab.symm)
  have hsq : 0 ≤ c ^ 2 - ‖s‖ ^ 2 := by
    nlinarith [norm_nonneg s]
  have hnorm : |(z * star s).re| ≤ ‖z‖ * ‖s‖ := by
    simpa only [norm_mul, norm_star] using Complex.abs_re_le_norm (z * star s)
  have hrealabs : |b - a| * c * ‖s‖ ^ 2 =
      |(z * star s).re| * (c ^ 2 - ‖s‖ ^ 2) := by
    simpa only [abs_mul, abs_of_pos hc, abs_of_nonneg (sq_nonneg ‖s‖),
      abs_of_nonneg hsq] using congrArg abs hreal
  by_cases hs : ‖s‖ = 0
  · rw [hs]
    positivity
  have hspos : 0 < ‖s‖ := lt_of_le_of_ne (norm_nonneg s) (Ne.symm hs)
  have hle : |b - a| * c * ‖s‖ ^ 2 ≤ ‖z‖ * ‖s‖ * c ^ 2 := by
    rw [hrealabs]
    calc
      _ ≤ (‖z‖ * ‖s‖) * (c ^ 2 - ‖s‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hnorm hsq
      _ ≤ ‖z‖ * ‖s‖ * c ^ 2 :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)
  have hcancel : |b - a| * ‖s‖ ≤ ‖z‖ * c := by
    apply (mul_le_mul_iff_right₀ (mul_pos hc hspos)).mp
    calc
      c * ‖s‖ * (|b - a| * ‖s‖) = |b - a| * c * ‖s‖ ^ 2 := by ring
      _ ≤ ‖z‖ * ‖s‖ * c ^ 2 := hle
      _ = c * ‖s‖ * (‖z‖ * c) := by ring
  apply (le_div_iff₀ hgap).2
  nlinarith [norm_nonneg z]

end OMA.S_mo_39063

end Rotation

section Jacobi

namespace OMA.S_mo_39063

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sum_two (p q : ι) (hpq : p ≠ q) (f g : ι → ℂ) :
    (∑ i, if i = p then f i else if i = q then g i else 0) = f p + g q := by
  calc
    _ = ∑ i, ((if i = p then f i else 0) + (if i = q then g i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hip : i = p <;> by_cases hiq : i = q <;> simp_all
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private theorem conj_ite (P : Prop) [Decidable P] (a b : ℂ) :
    star (if P then a else b) = if P then star a else star b := by
  by_cases h : P <;> simp [h]

theorem mul_givens_apply (A : Matrix ι ι ℂ) (p q i j : ι) (c : ℝ) (s : ℂ)
    (hpq : p ≠ q) :
    (A * givens p q c s) i j =
      if j = p then A i p * c - A i q * star s
      else if j = q then A i p * s + A i q * c else A i j := by
  by_cases hjp : j = p
  · subst j
    simp only [Matrix.mul_apply, givens, ite_true, mul_ite, mul_neg, mul_zero,
      sub_eq_add_neg]
    exact sum_two p q hpq _ _
  · by_cases hjq : j = q
    · subst j
      simp only [Matrix.mul_apply, givens, if_neg (Ne.symm hpq), ite_true, mul_ite,
        mul_zero]
      exact sum_two p q hpq _ _
    · simp [Matrix.mul_apply, givens, hjp, hjq, mul_ite]

theorem conjTranspose_givens_mul_apply (A : Matrix ι ι ℂ) (p q i j : ι)
    (c : ℝ) (s : ℂ) (hpq : p ≠ q) :
    ((givens p q c s)ᴴ * A) i j =
      if i = p then c * A p j - s * A q j
      else if i = q then star s * A p j + c * A q j else A i j := by
  by_cases hip : i = p
  · subst i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, givens, ite_true,
      conj_ite, star_neg, star_zero, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_self_apply,
      ite_mul, zero_mul, neg_mul, sub_eq_add_neg]
    exact sum_two p q hpq _ _
  · by_cases hiq : i = q
    · subst i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, givens,
        if_neg (Ne.symm hpq), ite_true, conj_ite, star_zero, Complex.star_def,
        Complex.conj_ofReal, ite_mul, zero_mul]
      exact sum_two p q hpq _ _
    · simp [Matrix.mul_apply, givens, hip, hiq, ite_mul]

theorem jacobi_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (p q : ι) (c : ℝ) (s : ℂ) : (jacobi A p q c s).IsHermitian := by
  exact isHermitian_conjTranspose_mul_mul _ hA

theorem jacobi_pivot (A : Matrix ι ι ℂ) (p q : ι) (c : ℝ) (s : ℂ)
    (hpq : p ≠ q) :
    jacobi A p q c s p q =
      c * (A p p * s + A p q * c) - s * (A q p * s + A q q * c) := by
  rw [jacobi, Matrix.mul_assoc, conjTranspose_givens_mul_apply _ _ _ _ _ _ _ hpq]
  simp only [ite_true, mul_givens_apply _ _ _ _ _ _ _ hpq,
    if_neg (Ne.symm hpq)]

omit [Fintype ι] [DecidableEq ι] in
theorem hermitian_diag_real {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    ((A i i).re : ℂ) = A i i := by
  have h := congrArg Complex.im (hA.apply i i)
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im, Complex.star_def, Complex.conj_im] at h ⊢
    linarith

theorem givens_conjTranspose_mul_self (p q : ι) (c : ℝ) (s : ℂ) (hpq : p ≠ q)
    (hnorm : c ^ 2 + ‖s‖ ^ 2 = 1) :
    (givens p q c s)ᴴ * givens p q c s = 1 := by
  have hnormC : (c : ℂ) ^ 2 + (‖s‖ : ℂ) ^ 2 = 1 := by exact_mod_cast hnorm
  ext i j
  rw [conjTranspose_givens_mul_apply _ _ _ _ _ _ _ hpq]
  by_cases hip : i = p <;> by_cases hiq : i = q <;>
    by_cases hjp : j = p <;> by_cases hjq : j = q <;>
    simp_all [givens, Matrix.one_apply, Complex.mul_conj',
      Complex.conj_mul', ← pow_two, eq_comm]
  all_goals ring_nf at hnormC ⊢

theorem jacobi_outside_row (A : Matrix ι ι ℂ) (p q i j : ι) (c : ℝ) (s : ℂ)
    (hpq : p ≠ q) (hip : i ≠ p) (hiq : i ≠ q) :
    jacobi A p q c s i j =
      if j = p then A i p * c - A i q * star s
      else if j = q then A i p * s + A i q * c else A i j := by
  rw [jacobi, mul_givens_apply _ _ _ _ _ _ _ hpq]
  simp only [conjTranspose_givens_mul_apply _ _ _ _ _ _ _ hpq, if_neg hip, if_neg hiq]

theorem jacobi_outside_column (A : Matrix ι ι ℂ) (p q i j : ι) (c : ℝ) (s : ℂ)
    (hpq : p ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) :
    jacobi A p q c s i j =
      if i = p then c * A p j - s * A q j
      else if i = q then star s * A p j + c * A q j else A i j := by
  rw [jacobi, Matrix.mul_assoc, conjTranspose_givens_mul_apply _ _ _ _ _ _ _ hpq]
  simp only [mul_givens_apply _ _ _ _ _ _ _ hpq, if_neg hjp, if_neg hjq]

theorem jacobi_diag_other (A : Matrix ι ι ℂ) (p q i : ι) (c : ℝ) (s : ℂ)
    (hpq : p ≠ q) (hip : i ≠ p) (hiq : i ≠ q) :
    jacobi A p q c s i i = A i i := by
  rw [jacobi_outside_row A p q i i c s hpq hip hiq]
  simp only [if_neg hip, if_neg hiq]

private theorem norm_mix_le (c : ℝ) (s x y : ℂ) (M : ℝ) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hy : ‖y‖ ≤ M) :
    ‖(c : ℂ) * x + s * y‖ ≤ ‖x‖ + ‖s‖ * M := by
  calc
    _ ≤ ‖(c : ℂ) * x‖ + ‖s * y‖ := norm_add_le _ _
    _ = c * ‖x‖ + ‖s‖ * ‖y‖ := by
      simp [Complex.norm_real, abs_of_nonneg hc0]
    _ ≤ ‖x‖ + ‖s‖ * M := by
      exact add_le_add (by nlinarith [norm_nonneg x])
        (mul_le_mul_of_nonneg_left hy (norm_nonneg s))

/-- Every off-diagonal entry can increase by at most sine times the largest
old off-diagonal modulus. This is a one-sided estimate, exactly what the
maximal-pivot elimination argument needs. -/
theorem jacobi_offdiag_growth {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (p q : ι) (c : ℝ) (s : ℂ) (hpq : p ≠ q) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hzero : jacobi A p q c s p q = 0) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ i j, i ≠ j → ‖A i j‖ ≤ M) :
    ∀ i j, i ≠ j → ‖jacobi A p q c s i j‖ ≤ ‖A i j‖ + ‖s‖ * M := by
  intro i j hij
  have hzero' : jacobi A p q c s q p = 0 := by
    have h := (jacobi_isHermitian hA p q c s).apply q p
    simpa [hzero] using h.symm
  by_cases hip : i = p
  · subst i
    by_cases hjq : j = q
    · subst j
      rw [hzero, norm_zero]
      positivity
    · rw [jacobi_outside_column A p q p j c s hpq (Ne.symm hij) hjq]
      simp only [ite_true]
      simpa only [norm_neg, neg_mul, sub_eq_add_neg] using
        norm_mix_le c (-s) (A p j) (A q j) M hc0 hc1
          (hbound q j (Ne.symm hjq))
  · by_cases hiq : i = q
    · subst i
      by_cases hjp : j = p
      · subst j
        rw [hzero', norm_zero]
        positivity
      · rw [jacobi_outside_column A p q q j c s hpq hjp (Ne.symm hij)]
        simp only [if_neg (Ne.symm hpq), ite_true]
        simpa only [norm_star, add_comm] using
          norm_mix_le c (star s) (A q j) (A p j) M hc0 hc1
            (hbound p j (Ne.symm hjp))
    · rw [jacobi_outside_row A p q i j c s hpq hip hiq]
      by_cases hjp : j = p
      · subst j
        simp only [ite_true]
        simpa only [norm_neg, norm_star, neg_mul, mul_neg, sub_eq_add_neg, mul_comm] using
          norm_mix_le c (-star s) (A i p) (A i q) M hc0 hc1 (hbound i q hiq)
      · by_cases hjq : j = q
        · subst j
          simp only [if_neg (Ne.symm hpq), ite_true]
          simpa only [mul_comm, add_comm] using
            norm_mix_le c s (A i q) (A i p) M hc0 hc1 (hbound i p hip)
        · simp only [if_neg hjp, if_neg hjq]
          exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg s) hM)

/-- A standard Jacobi step exists whenever the two diagonal entries differ.
This theorem supplies an actual unitary plane matrix, exact annihilation, and
the quantitative entry estimate used in the convergence proof. -/
theorem exists_jacobi_step {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (p q : ι) (hpq : p ≠ q) (hdiag : (A p p).re ≠ (A q q).re)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ i j, i ≠ j → ‖A i j‖ ≤ M) :
    ∃ c : ℝ, ∃ s : ℂ,
      0 < c ∧ c ≤ 1 ∧ ‖s‖ ≤ c ∧ c ^ 2 + ‖s‖ ^ 2 = 1 ∧
      (givens p q c s)ᴴ * givens p q c s = 1 ∧
      jacobi A p q c s p q = 0 ∧
      ‖s‖ ≤ ‖A p q‖ / |(A q q).re - (A p p).re| ∧
      ∀ i j, i ≠ j → ‖jacobi A p q c s i j‖ ≤ ‖A i j‖ +
        ‖A p q‖ * M / |(A q q).re - (A p p).re| := by
  obtain ⟨c, s, hc, hc1, hsc, hnorm, hkill, hs⟩ :=
    exists_complex_rotation (A p p).re (A q q).re (A p q) hdiag
  have hzero : jacobi A p q c s p q = 0 := by
    rw [jacobi_pivot A p q c s hpq, ← hermitian_diag_real hA p,
      ← hermitian_diag_real hA q, ← hA.apply q p]
    push_cast at hkill
    linear_combination hkill
  refine ⟨c, s, hc, hc1, hsc, hnorm,
    givens_conjTranspose_mul_self p q c s hpq hnorm, hzero, hs, ?_⟩
  intro i j hij
  apply (jacobi_offdiag_growth hA p q c s hpq hc.le hc1 hzero M hM hbound i j hij).trans
  apply add_le_add le_rfl
  simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hs hM

/-- Every Hermitian active block admits a standard small-angle Jacobi step,
including an active block with equal diagonal entries. -/
theorem exists_jacobi_step_unconditional {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (p q : ι) (hpq : p ≠ q) :
    ∃ c : ℝ, ∃ s : ℂ,
      0 < c ∧ c ≤ 1 ∧ ‖s‖ ≤ c ∧ c ^ 2 + ‖s‖ ^ 2 = 1 ∧
      (givens p q c s)ᴴ * givens p q c s = 1 ∧
      jacobi A p q c s p q = 0 := by
  obtain ⟨c, s, hc, hc1, hsc, hnorm, hkill⟩ :=
    exists_complex_rotation_unconditional (A p p).re (A q q).re (A p q)
  refine ⟨c, s, hc, hc1, hsc, hnorm,
    givens_conjTranspose_mul_self p q c s hpq hnorm, ?_⟩
  rw [jacobi_pivot A p q c s hpq, ← hermitian_diag_real hA p,
    ← hermitian_diag_real hA q, ← hA.apply q p]
  push_cast at hkill
  linear_combination hkill

omit [Fintype ι] [DecidableEq ι] in
theorem hermitian_diag_gap {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p q : ι) :
    ‖A p p - A q q‖ = |(A q q).re - (A p p).re| := by
  rw [← hermitian_diag_real hA p, ← hermitian_diag_real hA q,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  simp

/-- The sine bound holds for every valid small-angle annihilating step. -/
theorem jacobi_sine_le_pivot_div_gap {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (p q : ι) (c : ℝ) (s : ℂ) (hpq : p ≠ q)
    (hc : 0 < c) (hc1 : c ≤ 1) (hsc : ‖s‖ ≤ c)
    (hzero : jacobi A p q c s p q = 0) (hdiag : A p p ≠ A q q) :
    ‖s‖ ≤ ‖A p q‖ / ‖A p p - A q q‖ := by
  have hab : (A p p).re ≠ (A q q).re := by
    intro h
    apply hdiag
    rw [← hermitian_diag_real hA p, ← hermitian_diag_real hA q, h]
  have hkill : (((A p p).re - (A q q).re : ℝ) : ℂ) * c * s +
      A p q * (c : ℂ) ^ 2 - star (A p q) * s ^ 2 = 0 := by
    rw [jacobi_pivot A p q c s hpq, ← hermitian_diag_real hA p,
      ← hermitian_diag_real hA q, ← hA.apply q p] at hzero
    push_cast
    linear_combination hzero
  rw [hermitian_diag_gap hA p q]
  exact sine_le_pivot_div_gap _ _ _ _ _ hab hc hc1 hsc hkill

/-- A lower bound on the active diagonal gap gives a uniform quadratic-scale
entry-growth estimate for any standard small-angle annihilating step. -/
theorem jacobi_offdiag_growth_of_gap {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (p q : ι) (c : ℝ) (s : ℂ) (hpq : p ≠ q)
    (hc : 0 < c) (hc1 : c ≤ 1) (hsc : ‖s‖ ≤ c)
    (hzero : jacobi A p q c s p q = 0)
    (δ M : ℝ) (hδ : 0 < δ) (hgap : δ ≤ ‖A p p - A q q‖)
    (hM : 0 ≤ M) (hbound : ∀ i j, i ≠ j → ‖A i j‖ ≤ M) :
    ∀ i j, i ≠ j → ‖jacobi A p q c s i j‖ ≤
      ‖A i j‖ + ‖A p q‖ * M / δ := by
  have hdiag : A p p ≠ A q q := sub_ne_zero.mp (norm_pos_iff.mp (hδ.trans_le hgap))
  have hs : ‖s‖ ≤ ‖A p q‖ / δ :=
    (jacobi_sine_le_pivot_div_gap hA p q c s hpq hc hc1 hsc hzero hdiag).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) hδ hgap)
  intro i j hij
  apply (jacobi_offdiag_growth hA p q c s hpq hc.le hc1 hzero M hM hbound i j hij).trans
  apply add_le_add le_rfl
  simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hs hM

end OMA.S_mo_39063

end Jacobi

section Gap

namespace OMA.S_mo_39063

open Matrix Filter Topology Set
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def offDiagNorm (A : Matrix ι ι ℂ) : ℝ :=
  ‖A - Matrix.diagonal (Matrix.diag A)‖

theorem continuous_offDiagNorm : Continuous (offDiagNorm (ι := ι)) := by
  unfold offDiagNorm
  apply Continuous.norm
  apply continuous_id.sub
  apply continuous_matrix
  intro i j
  by_cases h : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq, Matrix.diag_apply, Function.comp_def] using
      ((continuous_apply i).comp (continuous_apply i) : Continuous fun A : Matrix ι ι ℂ => A i i)
  · simpa [Matrix.diagonal, h] using (continuous_const : Continuous fun _ : Matrix ι ι ℂ => (0 : ℂ))

theorem isClosed_charpoly_fiber (P : Polynomial ℂ) :
    IsClosed {A : Matrix ι ι ℂ | A.charpoly = P} := by
  have heq : {A : Matrix ι ι ℂ | A.charpoly = P} =
      ⋂ z : ℂ, {A : Matrix ι ι ℂ | (Matrix.scalar ι z - A).det = P.eval z} := by
    ext A
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h z
      rw [← Matrix.eval_charpoly, h]
    · intro h
      exact Polynomial.funext fun z => by rw [Matrix.eval_charpoly]; exact h z
  rw [heq]
  apply isClosed_iInter
  intro z
  exact isClosed_eq ((continuous_const.sub continuous_id).matrix_det) continuous_const

theorem finite_positive_lower_bound {κ : Type*} [Fintype κ]
    (r : κ → ℝ) (hr : ∀ i, 0 < r i) : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ r i := by
  classical
  have aux (s : Finset κ) : ∃ c : ℝ, 0 < c ∧ ∀ i ∈ s, c ≤ r i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨c, hc, hcs⟩ := ih
      refine ⟨min (r a) c, lt_min (hr a) hc, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hcs i hi)
  obtain ⟨c, hc, hcs⟩ := aux Finset.univ
  exact ⟨c, hc, fun i => hcs i (Finset.mem_univ _)⟩

/-- Compactness makes small off-diagonal error incompatible with a diagonal
collision on a bounded isospectral set having simple spectrum. -/
theorem uniform_diagonal_gap_budget (P : Polynomial ℂ) (hP : P.Separable) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Matrix ι ι ℂ, ‖A‖ ≤ R → A.charpoly = P →
      ∀ i j, i ≠ j → c ≤ offDiagNorm A + ‖A i i - A j j‖ := by
  let K : Set (Matrix ι ι ℂ) := Metric.closedBall 0 R ∩ {A | A.charpoly = P}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : Matrix ι ι ℂ) R).inter_right (isClosed_charpoly_fiber P)
  have hp (i j : ι) (hij : i ≠ j) (A : Matrix ι ι ℂ) (hA : A ∈ K) :
      0 < offDiagNorm A + ‖A i i - A j j‖ := by
    have h₁ : 0 ≤ offDiagNorm A := norm_nonneg _
    have h₂ : 0 ≤ ‖A i i - A j j‖ := norm_nonneg _
    by_contra! hle
    have hz : offDiagNorm A = 0 := by linarith
    have hd : A = Matrix.diagonal (Matrix.diag A) := sub_eq_zero.mp (norm_eq_zero.mp hz)
    have hsep : (∏ i, (Polynomial.X - Polynomial.C (Matrix.diag A i))).Separable := by
      rw [← Matrix.charpoly_diagonal, ← hd, hA.2]
      exact hP
    have hinj := Polynomial.separable_prod_X_sub_C_iff.mp hsep
    apply hij
    apply hinj
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith : ‖A i i - A j j‖ = 0))
  have hb (ij : ι × ι) : ∃ c : ℝ, 0 < c ∧ ∀ A ∈ K,
      ij.1 ≠ ij.2 → c ≤ offDiagNorm A + ‖A ij.1 ij.1 - A ij.2 ij.2‖ := by
    by_cases h : ij.1 = ij.2
    · exact ⟨1, by norm_num, fun _ _ hne => False.elim (hne h)⟩
    · have hcont : Continuous fun A : Matrix ι ι ℂ =>
          offDiagNorm A + ‖A ij.1 ij.1 - A ij.2 ij.2‖ := by
        apply continuous_offDiagNorm.add
        fun_prop
      obtain ⟨c, hc, hcb⟩ := hK.exists_forall_le' hcont.continuousOn (hp ij.1 ij.2 h)
      exact ⟨c, hc, fun A hA _ => hcb A hA⟩
  choose b hbpos hbb using hb
  obtain ⟨c, hc, hcb⟩ := finite_positive_lower_bound b hbpos
  refine ⟨c, hc, ?_⟩
  intro A hnorm hchar i j hij
  have hA : A ∈ K := ⟨by simpa using hnorm, hchar⟩
  exact (hcb (i,j)).trans (hbb (i,j) A hA hij)

theorem eventually_diagonal_gaps
    (A : ℕ → Matrix ι ι ℂ) (P : Polynomial ℂ) (hP : P.Separable)
    (R : ℝ) (hR : ∀ k, ‖A k‖ ≤ R) (hchar : ∀ k, (A k).charpoly = P)
    (hoff : Tendsto (fun k => offDiagNorm (A k)) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ i j, i ≠ j → δ ≤ ‖A k i i - A k j j‖ := by
  obtain ⟨c, hc, hgap⟩ := uniform_diagonal_gap_budget (ι := ι) P hP R
  refine ⟨c / 2, by positivity, ?_⟩
  have hev : ∀ᶠ k in atTop, offDiagNorm (A k) < c / 2 :=
    hoff.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < c / 2))
  filter_upwards [hev] with k hk
  intro i j hij
  have hb := hgap (A k) (hR k) (hchar k) i j hij
  linarith

end OMA.S_mo_39063

end Gap

section Energy

namespace OMA.S_mo_39063

noncomputable section

open Matrix Finset Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared Frobenius norm. -/
def totalSq (A : Matrix ι ι ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

omit [DecidableEq ι] in
theorem totalSq_nonneg (A : Matrix ι ι ℂ) : 0 ≤ totalSq A := by
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _

theorem offSq_nonneg (A : Matrix ι ι ℂ) : 0 ≤ offSq A := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  split_ifs <;> positivity

theorem error_nonneg (A : Matrix ι ι ℂ) : 0 ≤ error A := Real.sqrt_nonneg _

theorem error_sq (A : Matrix ι ι ℂ) : error A ^ 2 = offSq A :=
  Real.sq_sqrt (offSq_nonneg A)

theorem offSq_eq_totalSq_sub_diag (A : Matrix ι ι ℂ) :
    offSq A = totalSq A - ∑ i, ‖A i i‖ ^ 2 := by
  have hmask (i j : ι) : (if i = j then 0 else ‖A i j‖ ^ 2) =
      ‖A i j‖ ^ 2 - (if i = j then ‖A i i‖ ^ 2 else 0) := by
    by_cases h : i = j <;> simp [h]
  simp_rw [offSq, hmask, Finset.sum_sub_distrib]
  simp [totalSq]

omit [DecidableEq ι] in
theorem norm_sq_entry_le_totalSq (A : Matrix ι ι ℂ) (i j : ι) :
    ‖A i j‖ ^ 2 ≤ totalSq A := by
  calc
    ‖A i j‖ ^ 2 ≤ ∑ j, ‖A i j‖ ^ 2 :=
      single_le_sum (fun j _ => sq_nonneg ‖A i j‖) (mem_univ j)
    _ ≤ totalSq A := by
      unfold totalSq
      exact single_le_sum (fun i _ => sum_nonneg fun j _ => sq_nonneg ‖A i j‖) (mem_univ i)

theorem norm_sq_entry_le_offSq (A : Matrix ι ι ℂ) (i j : ι) (hij : i ≠ j) :
    ‖A i j‖ ^ 2 ≤ offSq A := by
  have hnon (i j : ι) : 0 ≤ (if i = j then 0 else ‖A i j‖ ^ 2) := by
    split_ifs <;> positivity
  calc
    ‖A i j‖ ^ 2 = (if i = j then 0 else ‖A i j‖ ^ 2) := by simp [hij]
    _ ≤ ∑ j, if i = j then 0 else ‖A i j‖ ^ 2 :=
      single_le_sum (fun j _ => hnon i j) (mem_univ _)
    _ ≤ offSq A := single_le_sum
      (fun i _ => sum_nonneg fun j _ => hnon i j) (mem_univ _)

theorem norm_entry_le_error (A : Matrix ι ι ℂ) (i j : ι) (hij : i ≠ j) :
    ‖A i j‖ ≤ error A := by
  have h := norm_sq_entry_le_offSq A i j hij
  have hn := error_nonneg A
  rw [← error_sq] at h
  nlinarith [norm_nonneg (A i j)]

open scoped Matrix.Norms.Frobenius in
/-- Agreement with Mathlib's standard matrix norm on the off-diagonal part. -/
theorem error_eq_frobenius_offdiag (A : Matrix ι ι ℂ) :
    error A = ‖A - Matrix.diagonal (Matrix.diag A)‖ := by
  rw [Matrix.frobenius_norm_def, error, Real.sqrt_eq_rpow]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hij : i = j <;> simp [hij, Matrix.diagonal, Matrix.diag]

omit [DecidableEq ι] in
theorem totalSq_eq_trace (A : Matrix ι ι ℂ) :
    (totalSq A : ℂ) = Matrix.trace (Aᴴ * A) := by
  simp only [totalSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
  push_cast
  exact Finset.sum_comm

theorem totalSq_unitary_conj (A U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    totalSq (Uᴴ * A * U) = totalSq A := by
  have hUU : U * Uᴴ = 1 := by simpa only [mul_eq_one_comm] using hU
  apply Complex.ofReal_injective
  rw [totalSq_eq_trace, totalSq_eq_trace]
  calc
    Matrix.trace ((Uᴴ * A * U)ᴴ * (Uᴴ * A * U)) =
        Matrix.trace (Uᴴ * ((Aᴴ * A) * U)) := by
      congr 1
      calc
        _ = Uᴴ * Aᴴ * (U * Uᴴ) * A * U := by simp [Matrix.mul_assoc]
        _ = _ := by simp [hUU, Matrix.mul_assoc]
    _ = Matrix.trace (((Aᴴ * A) * U) * Uᴴ) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Aᴴ * A) := by simp [Matrix.mul_assoc, hUU]

theorem charpoly_unitary_conj (A U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    (Uᴴ * A * U).charpoly = A.charpoly := by
  have hUU : U * Uᴴ = 1 := by simpa only [mul_eq_one_comm] using hU
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm]
  simp [Matrix.mul_assoc, hUU]

theorem totalSq_jacobi (A : Matrix ι ι ℂ) (p q : ι) (c : ℝ) (s : ℂ)
    (hpq : p ≠ q) (hnorm : c ^ 2 + ‖s‖ ^ 2 = 1) :
    totalSq (jacobi A p q c s) = totalSq A :=
  totalSq_unitary_conj A _ (givens_conjTranspose_mul_self p q c s hpq hnorm)

theorem charpoly_jacobi (A : Matrix ι ι ℂ) (p q : ι) (c : ℝ) (s : ℂ)
    (hpq : p ≠ q) (hnorm : c ^ 2 + ‖s‖ ^ 2 = 1) :
    (jacobi A p q c s).charpoly = A.charpoly :=
  charpoly_unitary_conj A _ (givens_conjTranspose_mul_self p q c s hpq hnorm)

open scoped Matrix.Norms.Frobenius in
theorem frobenius_norm_eq_sqrt_totalSq (A : Matrix ι ι ℂ) :
    ‖A‖ = Real.sqrt (totalSq A) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, totalSq]

open scoped Matrix.Norms.Frobenius in
theorem frobenius_norm_jacobi (A : Matrix ι ι ℂ) (p q : ι) (c : ℝ) (s : ℂ)
    (hpq : p ≠ q) (hnorm : c ^ 2 + ‖s‖ ^ 2 = 1) :
    ‖jacobi A p q c s‖ = ‖A‖ := by
  rw [frobenius_norm_eq_sqrt_totalSq, frobenius_norm_eq_sqrt_totalSq,
    totalSq_jacobi A p q c s hpq hnorm]

theorem error_eq_offDiagNorm (A : Matrix ι ι ℂ) : error A = offDiagNorm A :=
  error_eq_frobenius_offdiag A

/-- The active two-by-two block preserves its squared Frobenius norm. -/
theorem jacobi_block_energy (A : Matrix ι ι ℂ) (p q : ι) (c : ℝ) (s : ℂ)
    (hpq : p ≠ q) (hnorm : c ^ 2 + ‖s‖ ^ 2 = 1) :
    let B := jacobi A p q c s
    ‖B p p‖ ^ 2 + ‖B p q‖ ^ 2 + ‖B q p‖ ^ 2 + ‖B q q‖ ^ 2 =
      ‖A p p‖ ^ 2 + ‖A p q‖ ^ 2 + ‖A q p‖ ^ 2 + ‖A q q‖ ^ 2 := by
  let e : Fin 2 → ι := fun i => if i = 0 then p else q
  have hblock : (jacobi A p q c s).submatrix e e =
      jacobi (A.submatrix e e) 0 1 c s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.submatrix_apply, e, jacobi, Matrix.mul_assoc,
        conjTranspose_givens_mul_apply, mul_givens_apply, hpq, Ne.symm hpq] <;> ring
  have hb := totalSq_jacobi (A.submatrix e e) 0 1 c s (by decide) hnorm
  rw [← hblock] at hb
  simpa [totalSq, Fin.sum_univ_two, Matrix.submatrix_apply, e, add_assoc] using hb

/-- Exact decrease of the squared off-diagonal Frobenius norm. -/
theorem offSq_jacobi (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (p q : ι) (c : ℝ) (s : ℂ) (hpq : p ≠ q)
    (hnorm : c ^ 2 + ‖s‖ ^ 2 = 1) (hkill : jacobi A p q c s p q = 0) :
    offSq (jacobi A p q c s) = offSq A - 2 * ‖A p q‖ ^ 2 := by
  let B := jacobi A p q c s
  have hB : B.IsHermitian := jacobi_isHermitian hA p q c s
  have hkill' : B q p = 0 := by
    have hb := hB.apply q p
    simpa [B, hkill] using hb.symm
  have hsym : ‖A q p‖ = ‖A p q‖ := by
    simpa only [norm_star] using congrArg norm (hA.apply p q)
  have hblock := jacobi_block_energy A p q c s hpq hnorm
  change ‖B p p‖ ^ 2 + ‖B p q‖ ^ 2 + ‖B q p‖ ^ 2 + ‖B q q‖ ^ 2 = _ at hblock
  have hkillB : B p q = 0 := hkill
  rw [hkillB, hkill', norm_zero, zero_pow (by decide : 2 ≠ 0), hsym] at hblock
  have hdiag (i : ι) (hip : i ≠ p) (hiq : i ≠ q) : B i i = A i i := by
    dsimp [B]
    rw [jacobi_outside_row A p q i i c s hpq hip hiq]
    simp [hip, hiq]
  have hdiff (i : ι) : ‖B i i‖ ^ 2 - ‖A i i‖ ^ 2 =
      (if i = p then ‖B p p‖ ^ 2 - ‖A p p‖ ^ 2 else 0) +
      (if i = q then ‖B q q‖ ^ 2 - ‖A q q‖ ^ 2 else 0) := by
    by_cases hip : i = p
    · subst i
      simp [hpq]
    · by_cases hiq : i = q
      · subst i
        simp [Ne.symm hpq]
      · simp [hip, hiq, hdiag i hip hiq]
  have hsum : (∑ i, ‖B i i‖ ^ 2) - ∑ i, ‖A i i‖ ^ 2 =
      (‖B p p‖ ^ 2 - ‖A p p‖ ^ 2) + (‖B q q‖ ^ 2 - ‖A q q‖ ^ 2) := by
    rw [← sum_sub_distrib]
    rw [show (∑ i, (‖B i i‖ ^ 2 - ‖A i i‖ ^ 2)) =
        ∑ i, ((if i = p then ‖B p p‖ ^ 2 - ‖A p p‖ ^ 2 else 0) +
          (if i = q then ‖B q q‖ ^ 2 - ‖A q q‖ ^ 2 else 0)) from
      sum_congr rfl (fun i _ => hdiff i)]
    rw [sum_add_distrib]
    simp
  have hsum' : (∑ i, ‖B i i‖ ^ 2) = (∑ i, ‖A i i‖ ^ 2) + 2 * ‖A p q‖ ^ 2 := by
    linarith
  change offSq B = _
  rw [offSq_eq_totalSq_sub_diag, offSq_eq_totalSq_sub_diag, hsum']
  have ht : totalSq B = totalSq A := totalSq_jacobi A p q c s hpq hnorm
  rw [ht]
  ring

theorem error_jacobi_le (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (p q : ι) (c : ℝ) (s : ℂ) (hpq : p ≠ q)
    (hnorm : c ^ 2 + ‖s‖ ^ 2 = 1) (hkill : jacobi A p q c s p q = 0) :
    error (jacobi A p q c s) ≤ error A := by
  apply Real.sqrt_le_sqrt
  rw [offSq_jacobi A hA p q c s hpq hnorm hkill]
  linarith [sq_nonneg ‖A p q‖]

/-- A coarse but sufficient maximum-pivot bound, avoiding any ordering on the
matrix index type. -/
theorem offSq_le_card_sq_mul_max (A : Matrix ι ι ℂ) (p q : ι)
    (hmax : ∀ i j, i ≠ j → ‖A i j‖ ≤ ‖A p q‖) :
    offSq A ≤ (Fintype.card ι : ℝ) ^ 2 * ‖A p q‖ ^ 2 := by
  have hb (i j : ι) : (if i = j then 0 else ‖A i j‖ ^ 2) ≤ ‖A p q‖ ^ 2 := by
    by_cases hij : i = j
    · simp [hij]
    · simp only [if_neg hij]
      exact pow_le_pow_left₀ (norm_nonneg _) (hmax i j hij) 2
  calc
    offSq A ≤ ∑ _i : ι, ∑ _j : ι, ‖A p q‖ ^ 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j
    _ = _ := by simp; ring

/-- A uniform contraction factor; its sharpness is irrelevant to the asymptotic
quadratic improvement. -/
def contractionFactor (ι : Type*) [Fintype ι] : ℝ :=
  1 - ((Fintype.card ι : ℝ) ^ 2 + 1)⁻¹

omit [DecidableEq ι] in
theorem contractionFactor_nonneg : 0 ≤ contractionFactor ι := by
  have hd : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 + 1 := by
    nlinarith [sq_nonneg (Fintype.card ι : ℝ)]
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hd
  simp only [one_div] at hi
  unfold contractionFactor
  linarith

omit [DecidableEq ι] in
theorem contractionFactor_lt_one : contractionFactor ι < 1 := by
  have hi : 0 < ((Fintype.card ι : ℝ) ^ 2 + 1)⁻¹ := by positivity
  unfold contractionFactor
  linarith

theorem offSq_jacobi_contract (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (p q : ι) (c : ℝ) (s : ℂ) (hpq : p ≠ q)
    (hnorm : c ^ 2 + ‖s‖ ^ 2 = 1) (hkill : jacobi A p q c s p q = 0)
    (hmax : ∀ i j, i ≠ j → ‖A i j‖ ≤ ‖A p q‖) :
    offSq (jacobi A p q c s) ≤ contractionFactor ι * offSq A := by
  have hb := offSq_le_card_sq_mul_max A p q hmax
  have hd : 0 < (Fintype.card ι : ℝ) ^ 2 + 1 := by positivity
  have hb' : offSq A ≤ ((Fintype.card ι : ℝ) ^ 2 + 1) * ‖A p q‖ ^ 2 := by
    nlinarith [sq_nonneg ‖A p q‖]
  have hdiv : offSq A / ((Fintype.card ι : ℝ) ^ 2 + 1) ≤ ‖A p q‖ ^ 2 :=
    (div_le_iff₀ hd).2 (by simpa [mul_comm] using hb')
  rw [div_eq_mul_inv] at hdiv
  rw [offSq_jacobi A hA p q c s hpq hnorm hkill, contractionFactor]
  nlinarith [sq_nonneg ‖A p q‖]

/-- Global decay for an arbitrary sequence of genuine maximal-pivot Jacobi
rotations, including arbitrary ties and equal diagonal entries. -/
theorem error_tendsto_zero_of_jacobi
    (A : ℕ → Matrix ι ι ℂ) (p q : ℕ → ι) (c : ℕ → ℝ) (s : ℕ → ℂ)
    (hA : ∀ k, (A k).IsHermitian) (hpq : ∀ k, p k ≠ q k)
    (hnorm : ∀ k, c k ^ 2 + ‖s k‖ ^ 2 = 1)
    (hstep : ∀ k, A (k + 1) = jacobi (A k) (p k) (q k) (c k) (s k))
    (hkill : ∀ k, A (k + 1) (p k) (q k) = 0)
    (hmax : ∀ k i j, i ≠ j → ‖A k i j‖ ≤ ‖A k (p k) (q k)‖) :
    Tendsto (fun k => error (A k)) atTop (𝓝 0) := by
  have hc0 := contractionFactor_nonneg (ι := ι)
  have hc1 := contractionFactor_lt_one (ι := ι)
  have hcontract (k : ℕ) : offSq (A (k + 1)) ≤ contractionFactor ι * offSq (A k) := by
    rw [hstep k]
    apply offSq_jacobi_contract (A k) (hA k) (p k) (q k) (c k) (s k) (hpq k) (hnorm k)
    · simpa only [hstep k] using hkill k
    · exact hmax k
  have hb (k : ℕ) : offSq (A k) ≤ contractionFactor ι ^ k * offSq (A 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        offSq (A (k + 1)) ≤ contractionFactor ι * offSq (A k) := hcontract k
        _ ≤ contractionFactor ι * (contractionFactor ι ^ k * offSq (A 0)) :=
          mul_le_mul_of_nonneg_left ih hc0
        _ = _ := by rw [pow_succ]; ring
  have hs : Tendsto (fun k => offSq (A k)) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => offSq_nonneg (A k)) hb
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const (offSq (A 0))
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def, Real.sqrt_zero, error] using ht

end

end OMA.S_mo_39063

end Energy

section Elimination

/-!
# A one-step shorter quadratic block for maximal-pivot elimination

Source: https://mathoverflow.net/questions/39063

The combinatorial part of the proof: a vector with N coordinates, one already
zero, becomes uniformly O(D) after N-1 maximal-coordinate eliminations when each
other coordinate increases by at most D per step.
-/

namespace OMA.S_mo_39063

open Finset

/-- The only new ingredient in shortening a Jacobi sweep: one coordinate is
already zero before the block starts. -/
theorem maximal_elimination_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℕ → ι → ℝ) (p : ℕ → ι) (D : ℝ) (hD : 0 ≤ D)
    (hmax : ∀ k i, f k i ≤ f k (p k))
    (hzero : ∀ k, f (k + 1) (p k) = 0)
    (hinc : ∀ k i, i ≠ p k → f (k + 1) i ≤ f k i + D)
    (hstart : ∃ i, f 0 i = 0) :
    ∀ i, f (Fintype.card ι - 1) i ≤ (Fintype.card ι - 1 : ℕ) * D := by
  let bad (k : ℕ) : Finset ι := univ.filter (fun i => (k : ℝ) * D < f k i)
  have bad_sub (k : ℕ) : bad (k + 1) ⊆ (bad k).erase (p k) := by
    intro i hi
    have hi' : ((k + 1 : ℕ) : ℝ) * D < f (k + 1) i := (mem_filter.mp hi).2
    have hip : i ≠ p k := by
      intro heq
      rw [heq, hzero] at hi'
      exact (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg _) hD)) hi'
    refine mem_erase.mpr ⟨hip, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have hb := hinc k i hip
    push_cast at hi'
    nlinarith
  have bad_empty (k : ℕ) (hp : p k ∉ bad k) : bad k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hi' := (mem_filter.mp hi).2
    have hp' : ¬ (k : ℝ) * D < f k (p k) := by
      simpa only [bad, mem_filter, mem_univ, true_and] using hp
    exact hp' (hi'.trans_le (hmax k i))
  have hcard0 : (bad 0).card ≤ Fintype.card ι - 1 := by
    obtain ⟨i, hi⟩ := hstart
    have hb : bad 0 ⊆ univ.erase i := by
      intro j hj
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro hji
      have := (mem_filter.mp hj).2
      simp [hji, hi] at this
    calc
      (bad 0).card ≤ (univ.erase i).card := card_le_card hb
      _ = Fintype.card ι - 1 := by simp
  have hcard : ∀ k, (bad k).card ≤ Fintype.card ι - 1 - k := by
    intro k
    induction k with
    | zero => simpa using hcard0
    | succ k ih =>
      by_cases hp : p k ∈ bad k
      · have hb := card_le_card (bad_sub k)
        rw [card_erase_of_mem hp] at hb
        omega
      · have hb : bad (k + 1) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro i hi
          have := bad_sub k hi
          simp [bad_empty k hp] at this
        simp [hb]
  intro i
  by_contra hi
  have hmem : i ∈ bad (Fintype.card ι - 1) := by
    exact mem_filter.mpr ⟨mem_univ _, lt_of_not_ge hi⟩
  have hc := hcard (Fintype.card ι - 1)
  have hp := card_pos.mpr ⟨i, hmem⟩
  omega

end OMA.S_mo_39063

end Elimination

section Rates

/-!
# R-order supplied by a quadratic block estimate

A block of M steps squaring the error gives R-order at least 2^(1/M).
The conclusion is stated as an explicit double-exponential majorant, which
avoids conflating block convergence or R-order with a one-step Q-order.
-/

namespace OMA.S_mo_39063

open Filter
open scoped Topology

/-- Iteration of a quadratic block inequality. -/
theorem quadratic_blocks_bound
    (e : ℕ → ℝ) (M K : ℕ) (C : ℝ) (hC : 0 < C)
    (he : ∀ k, 0 ≤ e k)
    (hstart : C * e K ≤ Real.exp (-1))
    (hquad : ∀ k ≥ K, e (k + M) ≤ C * (e k) ^ 2) :
    ∀ j : ℕ, C * e (K + M * j) ≤ Real.exp (-((2 : ℝ) ^ j)) := by
  intro j
  induction j with
  | zero => simpa using hstart
  | succ j ih =>
    have hb := mul_le_mul_of_nonneg_left (hquad (K + M * j) (by omega)) hC.le
    have hs := pow_le_pow_left₀ (mul_nonneg hC.le (he _)) ih 2
    have heq : Real.exp (-((2 : ℝ) ^ j)) ^ 2 =
        Real.exp (-((2 : ℝ) ^ (j + 1))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num only [Nat.cast_ofNat]
      rw [pow_succ]
      ring
    rw [heq] at hs
    have hidx : K + M * (j + 1) = K + M * j + M := by simp [Nat.mul_add, Nat.add_assoc]
    rw [hidx]
    nlinarith

/-- A genuine R-order conclusion from the block recurrence, monotonicity and
convergence to zero. -/
theorem r_order_of_quadratic_blocks
    (e : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (C r : ℝ)
    (hC : 0 < C) (hr : 1 < r) (hrM : r ^ M = 2)
    (he : ∀ k, 0 ≤ e k) (hanti : Antitone e)
    (hlim : Tendsto e atTop (𝓝 0))
    (hquad : ∀ᶠ k in atTop, e (k + M) ≤ C * (e k) ^ 2) :
    HasROrderAtLeast e r := by
  have hsmall : ∀ᶠ k in atTop, e k < Real.exp (-1) / C :=
    (tendsto_order.1 hlim).2 _ (div_pos (Real.exp_pos _) hC)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hsmall.and hquad)
  have hstart : C * e K ≤ Real.exp (-1) := by
    have := (hK K le_rfl).1
    have := (lt_div_iff₀ hC).1 this
    nlinarith
  have hb := quadratic_blocks_bound e M K C hC he hstart (fun k hk => (hK k hk).2)
  have hr0 : 0 < r := by linarith
  have hden : 0 < 2 * r ^ K := by positivity
  refine ⟨hr, C⁻¹, (2 * r ^ K)⁻¹, inv_pos.mpr hC, inv_pos.mpr hden, K, ?_⟩
  intro k hk
  let j := (k - K) / M
  have hlo : K + M * j ≤ k := by
    have := Nat.mul_div_le (k - K) M
    dsimp [j]
    omega
  have hupp : k ≤ K + M * (j + 1) := by
    have hrem := Nat.mod_lt (k - K) hM
    have hdec := Nat.div_add_mod (k - K) M
    dsimp [j]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hpower : r ^ k ≤ (2 * r ^ K) * (2 : ℝ) ^ j := by
    calc
      r ^ k ≤ r ^ (K + M * (j + 1)) := pow_le_pow_right₀ hr.le hupp
      _ = r ^ K * (r ^ M) ^ (j + 1) := by rw [pow_add, pow_mul]
      _ = (2 * r ^ K) * (2 : ℝ) ^ j := by rw [hrM, pow_succ]; ring
  have hscale : (2 * r ^ K)⁻¹ * r ^ k ≤ (2 : ℝ) ^ j := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hden).2 (by simpa [mul_comm] using hpower)
  have hexp : Real.exp (-((2 : ℝ) ^ j)) ≤
      Real.exp (-(2 * r ^ K)⁻¹ * r ^ k) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hbound : e k ≤ C⁻¹ * Real.exp (-((2 : ℝ) ^ j)) := by
    apply (mul_le_mul_iff_of_pos_left hC).mp
    calc
      C * e k ≤ C * e (K + M * j) := mul_le_mul_of_nonneg_left (hanti hlo) hC.le
      _ ≤ Real.exp (-((2 : ℝ) ^ j)) := hb j
      _ = C * (C⁻¹ * Real.exp (-((2 : ℝ) ^ j))) := by field_simp
  exact hbound.trans (mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hC.le))

/-- The block rate exceeds one. -/
lemma block_rate_gt_one (M : ℕ) (hM : 0 < M) :
    1 < (2 : ℝ) ^ (M : ℝ)⁻¹ := by
  apply Real.one_lt_rpow
  · norm_num
  · positivity

/-- The M-th power of the rate is two. -/
lemma block_rate_pow (M : ℕ) (hM : 0 < M) :
    ((2 : ℝ) ^ (M : ℝ)⁻¹) ^ M = 2 := by
  exact Real.rpow_inv_natCast_pow (by norm_num) (by omega)

/-- The canonical rate corresponding to a block of length M. -/
theorem canonical_r_order_of_quadratic_blocks
    (e : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (C : ℝ) (hC : 0 < C)
    (he : ∀ k, 0 ≤ e k) (hanti : Antitone e)
    (hlim : Tendsto e atTop (𝓝 0))
    (hquad : ∀ᶠ k in atTop, e (k + M) ≤ C * (e k) ^ 2) :
    HasROrderAtLeast e ((2 : ℝ) ^ (M : ℝ)⁻¹) :=
  r_order_of_quadratic_blocks e M hM C _ hC
    (block_rate_gt_one M hM) (block_rate_pow M hM) he hanti hlim hquad

/-- Shortening a nontrivial block by one strictly improves the guaranteed rate. -/
theorem shortened_block_rate_improves (N : ℕ) (hN : 1 < N) :
    (2 : ℝ) ^ (N : ℝ)⁻¹ < (2 : ℝ) ^ ((N - 1 : ℕ) : ℝ)⁻¹ := by
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hMp : 0 < ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < N - 1 by omega)
  apply (inv_lt_inv₀ hNp hMp).2
  exact_mod_cast (show N - 1 < N by omega)

end OMA.S_mo_39063

end Rates

section Trajectory

namespace OMA.S_mo_39063

open Matrix Finset Filter
open scoped Topology Matrix.Norms.Frobenius

theorem card_upperPair (n : ℕ) : Fintype.card (UpperPair n) = n.choose 2 := by
  rw [Fintype.card_subtype]
  simpa using (Fintype.card_product_filter_lt (α := Fin n))

namespace StandardJacobiTrajectory

variable {n : ℕ} (T : StandardJacobiTrajectory n)

theorem pivot_ne (k : ℕ) : (T.pivot k).1.1 ≠ (T.pivot k).1.2 :=
  ne_of_lt (T.pivot k).2

theorem hermitian (k : ℕ) : (T.matrix k).IsHermitian := by
  induction k with
  | zero => exact T.initial_hermitian
  | succ k ih =>
    rw [T.update]
    exact jacobi_isHermitian ih _ _ _ _

theorem error_antitone : Antitone (fun k => error (T.matrix k)) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [T.update]
  apply error_jacobi_le (T.matrix k) (T.hermitian k) _ _ _ _
    (T.pivot_ne k) (T.normalized k)
  simpa only [T.update] using T.annihilated k

theorem error_tendsto_zero : Tendsto (fun k => error (T.matrix k)) atTop (𝓝 0) :=
  error_tendsto_zero_of_jacobi T.matrix (fun k => (T.pivot k).1.1)
    (fun k => (T.pivot k).1.2) T.cosine T.sine T.hermitian T.pivot_ne
    T.normalized T.update T.annihilated T.maximal

theorem norm_invariant (k : ℕ) : ‖T.matrix k‖ = ‖T.matrix 0‖ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [T.update, frobenius_norm_jacobi _ _ _ _ _ (T.pivot_ne k) (T.normalized k), ih]

theorem charpoly_invariant (k : ℕ) : (T.matrix k).charpoly = (T.matrix 0).charpoly := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [T.update, charpoly_jacobi _ _ _ _ _ (T.pivot_ne k) (T.normalized k), ih]

theorem eventual_gaps (hsep : (T.matrix 0).charpoly.Separable) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ i j, i ≠ j →
      δ ≤ ‖T.matrix k i i - T.matrix k j j‖ := by
  obtain ⟨δ, hδ, hev⟩ := eventually_diagonal_gaps T.matrix (T.matrix 0).charpoly hsep
    ‖T.matrix 0‖ (fun k => le_of_eq (T.norm_invariant k)) T.charpoly_invariant
    (by simpa only [← error_eq_offDiagNorm] using T.error_tendsto_zero)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  exact ⟨δ, hδ, K, hK⟩

end StandardJacobiTrajectory

end OMA.S_mo_39063

end Trajectory

section Existence

namespace OMA.S_mo_39063

open Matrix Finset

/-- A Hermitian matrix of size at least two has a maximal off-diagonal entry
represented in its upper triangle. -/
theorem exists_maximal_upperPair {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    ∃ p : UpperPair n, ∀ i j, i ≠ j → ‖A i j‖ ≤ ‖A p.1.1 p.1.2‖ := by
  classical
  have h0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  have h1 : 1 < n := lt_of_lt_of_le (by decide : 1 < 2) hn
  let first : UpperPair n := ⟨(⟨0, h0⟩, ⟨1, h1⟩), by change (0 : ℕ) < 1; decide⟩
  have hne : (univ : Finset (UpperPair n)).Nonempty := ⟨first, mem_univ _⟩
  obtain ⟨p, _, hp⟩ :=
    Finset.exists_max_image univ (fun p : UpperPair n => ‖A p.1.1 p.1.2‖) hne
  refine ⟨p, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hp ⟨(i, j), hlt⟩ (mem_univ _)
  · rw [← hA.apply i j, norm_star]
    exact hp ⟨(j, i), hgt⟩ (mem_univ _)

private structure StepData {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) where
  pivot : UpperPair n
  cosine : ℝ
  sine : ℂ
  cosine_pos : 0 < cosine
  cosine_le_one : cosine ≤ 1
  small_angle : ‖sine‖ ≤ cosine
  normalized : cosine ^ 2 + ‖sine‖ ^ 2 = 1
  annihilated : jacobi A pivot.1.1 pivot.1.2 cosine sine pivot.1.1 pivot.1.2 = 0
  maximal : ∀ i j, i ≠ j → ‖A i j‖ ≤ ‖A pivot.1.1 pivot.1.2‖

private theorem stepData_nonempty {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) : Nonempty (StepData A) := by
  obtain ⟨p, hp⟩ := exists_maximal_upperPair hn A hA
  obtain ⟨c, s, hc, hc1, hsc, hnorm, _, hkill⟩ :=
    exists_jacobi_step_unconditional hA p.1.1 p.1.2 (ne_of_lt p.2)
  exact ⟨⟨p, c, s, hc, hc1, hsc, hnorm, hkill, hp⟩⟩

/-- The trajectory assumptions are nonvacuous for every Hermitian initial
matrix of size at least two. The algorithm continues validly even if all
off-diagonal entries become zero. -/
theorem exists_standardJacobiTrajectory {n : ℕ} (hn : 2 ≤ n)
    (A₀ : Matrix (Fin n) (Fin n) ℂ) (hA₀ : A₀.IsHermitian) :
    ∃ T : StandardJacobiTrajectory n, T.matrix 0 = A₀ := by
  classical
  let H := {A : Matrix (Fin n) (Fin n) ℂ // A.IsHermitian}
  let data : (A : H) → StepData A.1 :=
    fun A => Classical.choice (stepData_nonempty hn A.1 A.2)
  let advance : H → H := fun A =>
    ⟨jacobi A.1 (data A).pivot.1.1 (data A).pivot.1.2 (data A).cosine (data A).sine,
      jacobi_isHermitian A.2 _ _ _ _⟩
  let sequence : ℕ → H := Nat.rec ⟨A₀, hA₀⟩ (fun _ A => advance A)
  let T : StandardJacobiTrajectory n := {
    matrix := fun k => (sequence k).1
    pivot := fun k => (data (sequence k)).pivot
    cosine := fun k => (data (sequence k)).cosine
    sine := fun k => (data (sequence k)).sine
    initial_hermitian := hA₀
    cosine_pos := fun k => (data (sequence k)).cosine_pos
    cosine_le_one := fun k => (data (sequence k)).cosine_le_one
    small_angle := fun k => (data (sequence k)).small_angle
    normalized := fun k => (data (sequence k)).normalized
    update := fun _ => rfl
    annihilated := fun k => (data (sequence k)).annihilated
    maximal := fun k => (data (sequence k)).maximal }
  exact ⟨T, rfl⟩

end OMA.S_mo_39063

end Existence

section Main

namespace OMA.S_mo_39063

open Matrix Finset Filter
open scoped Topology Matrix.Norms.Frobenius

namespace StandardJacobiTrajectory

variable {n : ℕ} (T : StandardJacobiTrajectory n)

/-- After one rotation there is already one zero upper-triangle coordinate.
Consequently only N-1 further maximal eliminations are needed. -/
theorem shortened_block_entry_bound (k : ℕ) (hk : 0 < k) (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ l ≥ k, ∀ i j, i ≠ j → δ ≤ ‖T.matrix l i i - T.matrix l j j‖) :
    ∀ ij : UpperPair n,
      ‖T.matrix (k + (n.choose 2 - 1)) ij.1.1 ij.1.2‖ ≤
        (n.choose 2 - 1 : ℕ) * (error (T.matrix k) ^ 2 / δ) := by
  let f (t : ℕ) (ij : UpperPair n) : ℝ := ‖T.matrix (k + t) ij.1.1 ij.1.2‖
  let p (t : ℕ) : UpperPair n := T.pivot (k + t)
  let D : ℝ := error (T.matrix k) ^ 2 / δ
  have hD : 0 ≤ D := div_nonneg (sq_nonneg _) hδ.le
  have hmax (t : ℕ) (ij : UpperPair n) : f t ij ≤ f t (p t) :=
    T.maximal (k + t) ij.1.1 ij.1.2 (ne_of_lt ij.2)
  have hzero (t : ℕ) : f (t + 1) (p t) = 0 := by
    dsimp [f, p]
    rw [← Nat.add_assoc, T.annihilated, norm_zero]
  have hinc (t : ℕ) (ij : UpperPair n) (_ : ij ≠ p t) :
      f (t + 1) ij ≤ f t ij + D := by
    have hbound (i j : Fin n) (hij : i ≠ j) :
        ‖T.matrix (k + t) i j‖ ≤ error (T.matrix k) :=
      (norm_entry_le_error _ i j hij).trans (T.error_antitone (Nat.le_add_right k t))
    have hkill : jacobi (T.matrix (k + t)) (T.pivot (k + t)).1.1
        (T.pivot (k + t)).1.2 (T.cosine (k + t)) (T.sine (k + t))
        (T.pivot (k + t)).1.1 (T.pivot (k + t)).1.2 = 0 := by
      simpa only [T.update] using T.annihilated (k + t)
    have hb := jacobi_offdiag_growth_of_gap (T.hermitian (k + t))
      (T.pivot (k + t)).1.1 (T.pivot (k + t)).1.2
      (T.cosine (k + t)) (T.sine (k + t)) (T.pivot_ne (k + t))
      (T.cosine_pos (k + t)) (T.cosine_le_one (k + t)) (T.small_angle (k + t))
      hkill δ (error (T.matrix k)) hδ
      (hgap (k + t) (Nat.le_add_right k t) _ _ (T.pivot_ne (k + t)))
      (error_nonneg _) hbound ij.1.1 ij.1.2 (ne_of_lt ij.2)
    have hp := hbound (T.pivot (k + t)).1.1 (T.pivot (k + t)).1.2 (T.pivot_ne (k + t))
    have hmul := mul_le_mul_of_nonneg_right hp (error_nonneg (T.matrix k))
    have hdiv := div_le_div_of_nonneg_right hmul hδ.le
    dsimp [f, D]
    rw [← Nat.add_assoc, T.update]
    exact hb.trans (add_le_add le_rfl (by simpa only [pow_two] using hdiv))
  have hstart : ∃ ij, f 0 ij = 0 := by
    refine ⟨T.pivot (k - 1), ?_⟩
    change ‖T.matrix k (T.pivot (k - 1)).1.1 (T.pivot (k - 1)).1.2‖ = 0
    have hz := T.annihilated (k - 1)
    rw [Nat.sub_add_cancel hk] at hz
    rw [hz, norm_zero]
  have hb := maximal_elimination_bound f p D hD hmax hzero hinc hstart
  simpa only [card_upperPair, f, D] using hb

/-- A precise N-1-step quadratic estimate. -/
theorem shortened_block_bound (k : ℕ) (hk : 0 < k) (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ l ≥ k, ∀ i j, i ≠ j → δ ≤ ‖T.matrix l i i - T.matrix l j j‖) :
    error (T.matrix (k + (n.choose 2 - 1))) ≤
      ((n : ℝ) * (n.choose 2 - 1 : ℕ) / δ) * error (T.matrix k) ^ 2 := by
  let l := k + (n.choose 2 - 1)
  let B : ℝ := (n.choose 2 - 1 : ℕ) * (error (T.matrix k) ^ 2 / δ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp := T.shortened_block_entry_bound k hk δ hδ hgap (T.pivot l)
  change ‖T.matrix l (T.pivot l).1.1 (T.pivot l).1.2‖ ≤ B at hp
  have hs := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have he := offSq_le_card_sq_mul_max (T.matrix l) (T.pivot l).1.1
    (T.pivot l).1.2 (T.maximal l)
  simp only [Fintype.card_fin] at he
  have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg (n : ℝ))
  have hsq : error (T.matrix l) ^ 2 ≤ ((n : ℝ) * B) ^ 2 := by
    rw [error_sq]
    nlinarith
  have hnB : 0 ≤ (n : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB
  have hb : error (T.matrix l) ≤ (n : ℝ) * B := by
    nlinarith [error_nonneg (T.matrix l)]
  calc
    error (T.matrix (k + (n.choose 2 - 1))) ≤ (n : ℝ) * B := hb
    _ = _ := by dsimp [B]; ring

/-- The shortened estimate holds eventually for every trajectory of a
Hermitian matrix with simple spectrum. -/
theorem eventual_shortened_quadratic (hn : 3 ≤ n)
    (hsep : (T.matrix 0).charpoly.Separable) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      error (T.matrix (k + (n.choose 2 - 1))) ≤ C * error (T.matrix k) ^ 2 := by
  obtain ⟨δ, hδ, K, hK⟩ := T.eventual_gaps hsep
  have hN : 1 < n.choose 2 := by
    have h := Nat.choose_le_choose 2 hn
    norm_num at h
    omega
  have hM : 0 < n.choose 2 - 1 := by omega
  refine ⟨(n : ℝ) * (n.choose 2 - 1 : ℕ) / δ, by positivity, ?_⟩
  apply eventually_atTop.2
  refine ⟨max K 1, ?_⟩
  intro k hk
  apply T.shortened_block_bound k (by omega) δ hδ
  intro l hl i j hij
  exact hK l (by omega) i j hij

/-- An improved guaranteed R-order; the exact optimal order is not asserted. -/
theorem improved_r_order (hn : 3 ≤ n) (hsep : (T.matrix 0).charpoly.Separable) :
    HasROrderAtLeast (fun k => error (T.matrix k))
      ((2 : ℝ) ^ ((n.choose 2 - 1 : ℕ) : ℝ)⁻¹) ∧
    (2 : ℝ) ^ (n.choose 2 : ℝ)⁻¹ < (2 : ℝ) ^ ((n.choose 2 - 1 : ℕ) : ℝ)⁻¹ := by
  have hN : 1 < n.choose 2 := by
    have h := Nat.choose_le_choose 2 hn
    norm_num at h
    omega
  obtain ⟨C, hC, hquad⟩ := T.eventual_shortened_quadratic hn hsep
  exact ⟨canonical_r_order_of_quadratic_blocks (fun k => error (T.matrix k))
    (n.choose 2 - 1) (by omega) C hC (fun k => error_nonneg _)
    T.error_antitone T.error_tendsto_zero hquad,
    shortened_block_rate_improves _ hN⟩

end StandardJacobiTrajectory

end OMA.S_mo_39063

end Main

theorem OMA.solution : type_of% @OMA.S_mo_39063.main := by
  constructor
  · intro n hn A₀ hA₀
    exact OMA.S_mo_39063.exists_standardJacobiTrajectory hn A₀ hA₀
  · intro n hn T hsep
    exact ⟨T.eventual_shortened_quadratic hn hsep, T.improved_r_order hn hsep⟩
