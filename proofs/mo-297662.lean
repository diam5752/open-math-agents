import OMAStatements.S_mo_297662
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

section Basic

/-!
# Differential-entropy remainder: MathOverflow 297662

All expressions below are genuine Lebesgue integrals.  Integrability is
explicit wherever the real-valued integral is used, so its totalization on
nonintegrable functions cannot supply a spurious entropy identity.
-/


open MeasureTheory

namespace OMA.S_mo_297662.Proof

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma mul_log_div (x y : ℝ) (hy : y = 0 → x = 0) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  by_cases hx : x = 0
  · simp [hx]
  have hy0 : y ≠ 0 := fun h => hx (hy h)
  rw [Real.log_div hx hy0]
  ring

/-- The exact remainder is minus the forward relative entropy. -/
theorem remainder_eq_neg_kl {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hnf : ∫ x, f x ∂μ = 1) (hng : ∫ x, g x ∂μ = 1)
    (hff : Integrable (fun x => f x * Real.log (f x)) μ)
    (hgg : Integrable (fun x => g x * Real.log (g x)) μ)
    (hfg : Integrable (fun x => f x * Real.log (g x)) μ)
    (hzero : ∀ᵐ x ∂μ, g x = 0 → f x = 0) :
    remainder μ f g = - kl μ f g := by
  have hl : (fun x => (Real.log (g x) + 1) * (g x - f x)) =
      (fun x => (g x * Real.log (g x) - f x * Real.log (g x)) + g x - f x) := by
    funext x
    ring
  have hkl := integral_congr_ae (hzero.mono (fun x hx => mul_log_div (f x) (g x) hx))
  unfold remainder entropy linearTerm kl
  rw [hl, integral_sub (f := fun x => g x * Real.log (g x) -
      f x * Real.log (g x) + g x) ((hgg.sub hfg).add hg) hf,
    integral_add (f := fun x => g x * Real.log (g x) - f x * Real.log (g x))
      (hgg.sub hfg) hg, integral_sub hgg hfg, hnf, hng]
  rw [hkl, integral_sub hff hfg]
  ring

lemma pointwise_kl_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * Real.log (x / y) - x + y := by
  by_cases hx0 : x = 0
  · simpa [hx0] using hy.le
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hxpos)
  have hm := mul_le_mul_of_nonneg_left hlog hx
  have hlogneg : Real.log (y / x) = - Real.log (x / y) := by
    rw [Real.log_div (ne_of_gt hy) hx0, Real.log_div hx0 (ne_of_gt hy)]
    ring
  rw [hlogneg] at hm
  have hdiv : x * (y / x - 1) = y - x := by field_simp
  rw [hdiv] at hm
  linarith

lemma pointwise_kl_le_chiSquared {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (x / y) - x + y ≤ (x - y)^2 / y := by
  by_cases hx0 : x = 0
  · simp only [hx0, zero_div, zero_mul, sub_zero, zero_add, zero_sub, neg_sq]
    exact le_of_eq (by field_simp)
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hxpos hy)
  have hm := mul_le_mul_of_nonneg_left hlog hx
  have halg : x * (x / y - 1) - x + y = (x - y)^2 / y := by
    field_simp
    ring
  linarith

theorem kl_nonneg {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hnf : ∫ x, f x ∂μ = 1) (hng : ∫ x, g x ∂μ = 1)
    (hk : Integrable (fun x => f x * Real.log (f x / g x)) μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ f x ∧ 0 < g x) :
    0 ≤ kl μ f g := by
  have h := integral_nonneg_of_ae
    (hpos.mono (fun x hx => pointwise_kl_nonneg hx.1 hx.2))
  rw [integral_add (f := fun x => f x * Real.log (f x / g x) - f x)
    (hk.sub hf) hg, integral_sub hk hf, hnf, hng] at h
  simpa only [sub_add_cancel, kl] using h

/-- The natural upper bound is the weighted chi-squared integral. -/
theorem remainder_le_chiSquared {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hnf : ∫ x, f x ∂μ = 1) (hng : ∫ x, g x ∂μ = 1)
    (hff : Integrable (fun x => f x * Real.log (f x)) μ)
    (hgg : Integrable (fun x => g x * Real.log (g x)) μ)
    (hfg : Integrable (fun x => f x * Real.log (g x)) μ)
    (hs : Integrable (fun x => (f x - g x)^2 / g x) μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ f x ∧ 0 < g x) :
    |remainder μ f g| ≤ ∫ x, (f x - g x)^2 / g x ∂μ := by
  have hzero : ∀ᵐ x ∂μ, g x = 0 → f x = 0 := by
    filter_upwards [hpos] with x hx hzero
    exact False.elim ((ne_of_gt hx.2) hzero)
  have hk : Integrable (fun x => f x * Real.log (f x / g x)) μ :=
    (hff.sub hfg).congr (hzero.mono (fun x hx => (mul_log_div (f x) (g x) hx).symm))
  have hk0 := kl_nonneg hf hg hnf hng hk hpos
  have hint := integral_mono_ae ((hk.sub hf).add hg) hs
    (hpos.mono (fun x hx => pointwise_kl_le_chiSquared hx.1 hx.2))
  simp only [Pi.add_apply, Pi.sub_apply] at hint
  rw [integral_add (f := fun x => f x * Real.log (f x / g x) - f x)
    (hk.sub hf) hg, integral_sub hk hf, hnf, hng] at hint
  rw [remainder_eq_neg_kl hf hg hnf hng hff hgg hfg hzero, abs_neg,
    abs_of_nonneg hk0]
  simpa only [sub_add_cancel, kl] using hint

/-- A positive lower bound on the comparison density gives the advertised
quadratic remainder estimate. -/
theorem remainder_le_of_lower_bound {f g : α → ℝ} {m : ℝ}
    (hm : 0 < m)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hnf : ∫ x, f x ∂μ = 1) (hng : ∫ x, g x ∂μ = 1)
    (hff : Integrable (fun x => f x * Real.log (f x)) μ)
    (hgg : Integrable (fun x => g x * Real.log (g x)) μ)
    (hfg : Integrable (fun x => f x * Real.log (g x)) μ)
    (hs : Integrable (fun x => (f x - g x)^2) μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ f x ∧ m ≤ g x) :
    |remainder μ f g| ≤ sqdist μ f g / m := by
  have hzero : ∀ᵐ x ∂μ, g x = 0 → f x = 0 := by
    filter_upwards [hpos] with x hx hzero
    exact False.elim ((ne_of_gt (hm.trans_le hx.2)) hzero)
  have hk : Integrable (fun x => f x * Real.log (f x / g x)) μ :=
    (hff.sub hfg).congr (hzero.mono (fun x hx => (mul_log_div (f x) (g x) hx).symm))
  have hgpos : ∀ᵐ x ∂μ, 0 ≤ f x ∧ 0 < g x :=
    hpos.mono (fun x hx => ⟨hx.1, hm.trans_le hx.2⟩)
  have hk0 := kl_nonneg hf hg hnf hng hk hgpos
  rw [remainder_eq_neg_kl hf hg hnf hng hff hgg hfg hzero, abs_neg,
    abs_of_nonneg hk0]
  have hint := integral_mono_ae ((hk.sub hf).add hg) (hs.div_const m)
    (hpos.mono (fun x hx =>
      (pointwise_kl_le_chiSquared hx.1 (hm.trans_le hx.2)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hm hx.2)))
  simp only [Pi.add_apply, Pi.sub_apply] at hint
  rw [integral_add (f := fun x => f x * Real.log (f x / g x) - f x)
    (hk.sub hf) hg, integral_sub hk hf, hnf, hng,
    integral_div] at hint
  simpa only [sub_add_cancel, kl, sqdist] using hint

/-- The lower bound is needed only on the common support.  This version is
nonvacuous for compactly supported densities with Lebesgue reference measure. -/
theorem remainder_le_of_lower_bound_on_support {f g : α → ℝ} {m : ℝ}
    (hm : 0 < m)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hnf : ∫ x, f x ∂μ = 1) (hng : ∫ x, g x ∂μ = 1)
    (hff : Integrable (fun x => f x * Real.log (f x)) μ)
    (hgg : Integrable (fun x => g x * Real.log (g x)) μ)
    (hfg : Integrable (fun x => f x * Real.log (g x)) μ)
    (hs : Integrable (fun x => (f x - g x)^2) μ)
    (hpos : ∀ᵐ x ∂μ, (f x = 0 ∧ g x = 0) ∨ (0 ≤ f x ∧ m ≤ g x)) :
    |remainder μ f g| ≤ sqdist μ f g / m := by
  have hzero : ∀ᵐ x ∂μ, g x = 0 → f x = 0 := by
    filter_upwards [hpos] with x hx hzero
    rcases hx with hx | hx
    · exact hx.1
    · exact False.elim ((ne_of_gt (hm.trans_le hx.2)) hzero)
  have hk : Integrable (fun x => f x * Real.log (f x / g x)) μ :=
    (hff.sub hfg).congr (hzero.mono (fun x hx => (mul_log_div (f x) (g x) hx).symm))
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x * Real.log (f x / g x) - f x + g x := by
    filter_upwards [hpos] with x hx
    rcases hx with hx | hx
    · simp [hx.1, hx.2]
    · exact pointwise_kl_nonneg hx.1 (hm.trans_le hx.2)
  have hk0 := integral_nonneg_of_ae hnonneg
  rw [integral_add (f := fun x => f x * Real.log (f x / g x) - f x)
    (hk.sub hf) hg, integral_sub hk hf, hnf, hng] at hk0
  simp only [sub_add_cancel] at hk0
  change 0 ≤ kl μ f g at hk0
  have hbound : ∀ᵐ x ∂μ,
      f x * Real.log (f x / g x) - f x + g x ≤ (f x - g x)^2 / m := by
    filter_upwards [hpos] with x hx
    rcases hx with hx | hx
    · simp [hx.1, hx.2]
    · exact (pointwise_kl_le_chiSquared hx.1 (hm.trans_le hx.2)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hm hx.2)
  have hint := integral_mono_ae ((hk.sub hf).add hg) (hs.div_const m) hbound
  simp only [Pi.add_apply, Pi.sub_apply] at hint
  rw [integral_add (f := fun x => f x * Real.log (f x / g x) - f x)
    (hk.sub hf) hg, integral_sub hk hf, hnf, hng, integral_div] at hint
  rw [remainder_eq_neg_kl hf hg hnf hng hff hgg hfg hzero, abs_neg,
    abs_of_nonneg hk0]
  simpa only [sub_add_cancel, kl, sqdist] using hint

end OMA.S_mo_297662.Proof

end Basic

section Perturb

open MeasureTheory Set
open scoped Classical

namespace OMA.S_mo_297662.Proof

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Shrink the density on a set of mass `ε`, and compensate elsewhere. -/
def perturb (f : α → ℝ) (A : Set α) (ε : ℝ) : α → ℝ :=
  A.piecewise (fun x => ε * f x) (fun x => (1 + ε) * f x)

lemma perturb_integrable {f : α → ℝ} {A : Set α} (hf : Integrable f μ)
    (hA : MeasurableSet A) (ε : ℝ) : Integrable (perturb f A ε) μ :=
  Integrable.piecewise hA (hf.const_mul ε).integrableOn
    (hf.const_mul (1 + ε)).integrableOn

omit [MeasurableSpace α] in
lemma perturb_pos {f : α → ℝ} {A : Set α} {ε : ℝ}
    (hf : ∀ x, 0 < f x) (hε : 0 < ε) (x : α) :
    0 < perturb f A ε x := by
  classical
  by_cases hx : x ∈ A
  · simpa [perturb, hx] using mul_pos hε (hf x)
  · simpa [perturb, hx] using mul_pos (by linarith : 0 < 1 + ε) (hf x)

lemma perturb_normalized {f : α → ℝ} {A : Set α} {ε : ℝ}
    (hf : Integrable f μ) (hA : MeasurableSet A)
    (hnf : ∫ x, f x ∂μ = 1) (hmass : ∫ x in A, f x ∂μ = ε) :
    ∫ x, perturb f A ε x ∂μ = 1 := by
  classical
  unfold perturb
  rw [integral_piecewise hA (hf.const_mul ε).integrableOn
      (hf.const_mul (1 + ε)).integrableOn,
    integral_const_mul, integral_const_mul, setIntegral_compl hA hf, hnf, hmass]
  ring

lemma mul_log_mul (x c : ℝ) (hc : 0 < c) :
    x * Real.log (c * x) = x * Real.log x + Real.log c * x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.log_mul (ne_of_gt hc) hx]
  ring

lemma scaled_entropy (x c : ℝ) (hc : 0 < c) :
    (c * x) * Real.log (c * x) =
      c * (x * Real.log x) + (c * Real.log c) * x := by
  calc
    (c * x) * Real.log (c * x) = c * (x * Real.log (c * x)) := by ring
    _ = c * (x * Real.log x) + (c * Real.log c) * x := by
      rw [mul_log_mul x c hc]
      ring

lemma perturb_cross_integrable {f : α → ℝ} {A : Set α} {ε : ℝ}
    (hf : Integrable f μ) (hff : Integrable (fun x => f x * Real.log (f x)) μ)
    (hA : MeasurableSet A) (hε : 0 < ε) :
    Integrable (fun x => f x * Real.log (perturb f A ε x)) μ := by
  classical
  have heq : (fun x => f x * Real.log (perturb f A ε x)) =
      A.piecewise (fun x => f x * Real.log (f x) + Real.log ε * f x)
        (fun x => f x * Real.log (f x) + Real.log (1 + ε) * f x) := by
    funext x
    by_cases hx : x ∈ A
    · simp [perturb, hx, mul_log_mul _ _ hε]
    · simp [perturb, hx, mul_log_mul _ _ (by linarith : 0 < 1 + ε)]
  rw [heq]
  exact Integrable.piecewise hA (hff.add (hf.const_mul (Real.log ε))).integrableOn
    (hff.add (hf.const_mul (Real.log (1 + ε)))).integrableOn

lemma perturb_entropy_integrable {f : α → ℝ} {A : Set α} {ε : ℝ}
    (hf : Integrable f μ) (hff : Integrable (fun x => f x * Real.log (f x)) μ)
    (hA : MeasurableSet A) (hε : 0 < ε) :
    Integrable (fun x => perturb f A ε x * Real.log (perturb f A ε x)) μ := by
  classical
  have heq : (fun x => perturb f A ε x * Real.log (perturb f A ε x)) =
      A.piecewise (fun x => ε * (f x * Real.log (f x)) + (ε * Real.log ε) * f x)
        (fun x => (1 + ε) * (f x * Real.log (f x)) +
          ((1 + ε) * Real.log (1 + ε)) * f x) := by
    funext x
    by_cases hx : x ∈ A
    · simp [perturb, hx, scaled_entropy _ _ hε]
    · simp [perturb, hx, scaled_entropy _ _ (by linarith : 0 < 1 + ε)]
  rw [heq]
  exact Integrable.piecewise hA
    ((hff.const_mul ε).add (hf.const_mul (ε * Real.log ε))).integrableOn
    ((hff.const_mul (1 + ε)).add (hf.const_mul ((1 + ε) * Real.log (1 + ε)))).integrableOn

omit [MeasurableSpace α] in
lemma perturb_kl_integrand {f : α → ℝ} {A : Set α} {ε : ℝ}
    (hfpos : ∀ x, 0 < f x) (hε : 0 < ε) :
    (fun x => f x * Real.log (f x / perturb f A ε x)) =
      A.piecewise (fun x => -Real.log ε * f x)
        (fun x => -Real.log (1 + ε) * f x) := by
  classical
  funext x
  rw [mul_log_div (f x) (perturb f A ε x)
    (fun h => False.elim ((ne_of_gt (perturb_pos hfpos hε x)) h))]
  by_cases hx : x ∈ A
  · simp only [perturb, piecewise_eq_of_mem A _ _ hx]
    rw [mul_log_mul _ _ hε]
    ring
  · simp only [perturb, piecewise_eq_of_notMem A _ _ hx]
    rw [mul_log_mul _ _ (by linarith : 0 < 1 + ε)]
    ring

lemma perturb_kl_integrable {f : α → ℝ} {A : Set α} {ε : ℝ}
    (hf : Integrable f μ) (hfpos : ∀ x, 0 < f x) (hA : MeasurableSet A)
    (hε : 0 < ε) :
    Integrable (fun x => f x * Real.log (f x / perturb f A ε x)) μ := by
  rw [perturb_kl_integrand hfpos hε]
  exact Integrable.piecewise hA (hf.const_mul (-Real.log ε)).integrableOn
    (hf.const_mul (-Real.log (1 + ε))).integrableOn

/-- Exact relative entropy of the mass perturbation. -/
theorem perturb_kl {f : α → ℝ} {A : Set α} {ε : ℝ}
    (hf : Integrable f μ) (hfpos : ∀ x, 0 < f x) (hA : MeasurableSet A)
    (hnf : ∫ x, f x ∂μ = 1) (hmass : ∫ x in A, f x ∂μ = ε)
    (hε : 0 < ε) :
    kl μ f (perturb f A ε) = -ε * Real.log ε - (1 - ε) * Real.log (1 + ε) := by
  classical
  unfold kl
  rw [perturb_kl_integrand hfpos hε, integral_piecewise hA
    (hf.const_mul (-Real.log ε)).integrableOn
    (hf.const_mul (-Real.log (1 + ε))).integrableOn,
    integral_const_mul, integral_const_mul, setIntegral_compl hA hf, hnf, hmass]
  ring

lemma perturb_sqdist_integrable {f : α → ℝ} {A : Set α} {ε M : ℝ}
    (hf : Integrable f μ) (hbound : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hA : MeasurableSet A) :
    Integrable (fun x => (f x - perturb f A ε x)^2) μ := by
  classical
  have hf2 : Integrable (fun x => (f x)^2) μ :=
    (hf.const_mul M).mono_nonneg (hf.aestronglyMeasurable.pow 2)
      (Filter.Eventually.of_forall (fun x => sq_nonneg (f x)))
      (Filter.Eventually.of_forall (fun x => by
        nlinarith [(mul_le_mul_of_nonneg_left (hbound x).2 (hbound x).1)]))
  have heq : (fun x => (f x - perturb f A ε x)^2) =
      A.piecewise (fun x => (1 - ε)^2 * (f x)^2)
        (fun x => ε^2 * (f x)^2) := by
    funext x
    by_cases hx : x ∈ A <;> simp [perturb, hx] <;> ring
  rw [heq]
  exact Integrable.piecewise hA (hf2.const_mul ((1 - ε)^2)).integrableOn
    (hf2.const_mul (ε^2)).integrableOn

/-- The squared, unweighted L2 distance is at most `M ε(1−ε)`. -/
theorem perturb_sqdist_le {f : α → ℝ} {A : Set α} {ε M : ℝ}
    (hf : Integrable f μ) (hbound : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (hA : MeasurableSet A) (hnf : ∫ x, f x ∂μ = 1)
    (hmass : ∫ x in A, f x ∂μ = ε) :
    sqdist μ f (perturb f A ε) ≤ M * ε * (1 - ε) := by
  classical
  let B : α → ℝ := A.piecewise (fun x => M * (1 - ε)^2 * f x)
    (fun x => M * ε^2 * f x)
  have hB : Integrable B μ :=
    Integrable.piecewise hA (hf.const_mul (M * (1 - ε)^2)).integrableOn
      (hf.const_mul (M * ε^2)).integrableOn
  have hpoint : ∀ x, (f x - perturb f A ε x)^2 ≤ B x := by
    intro x
    have hsq : (f x)^2 ≤ M * f x := by
      nlinarith [mul_le_mul_of_nonneg_left (hbound x).2 (hbound x).1]
    by_cases hx : x ∈ A
    · have h := mul_le_mul_of_nonneg_left hsq (sq_nonneg (1 - ε))
      dsimp [perturb, B]
      simp only [piecewise_eq_of_mem A _ _ hx]
      nlinarith
    · have h := mul_le_mul_of_nonneg_left hsq (sq_nonneg ε)
      dsimp [perturb, B]
      simp only [piecewise_eq_of_notMem A _ _ hx]
      nlinarith
  have h := integral_mono (perturb_sqdist_integrable hf hbound hA) hB hpoint
  have hBI : ∫ x, B x ∂μ = M * ε * (1 - ε) := by
    dsimp [B]
    rw [integral_piecewise hA (hf.const_mul (M * (1 - ε)^2)).integrableOn
        (hf.const_mul (M * ε^2)).integrableOn,
      integral_const_mul, integral_const_mul, setIntegral_compl hA hf, hnf, hmass]
    ring
  rw [hBI] at h
  exact h

end OMA.S_mo_297662.Proof

end Perturb

section Mass

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_297662.Proof

/-- Every prescribed mass strictly between zero and one is attained by a
half-line under an integrable density on the real line. -/
theorem exists_halfline_mass {f : ℝ → ℝ} (hf : Integrable f)
    (hnf : ∫ x, f x = 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ t : ℝ, ∫ x in Iic t, f x = ε := by
  let F : ℝ → ℝ := fun t => ∫ x in Iic t, f x
  have heq : F = fun t => (∫ x in (0 : ℝ)..t, f x) + F 0 := by
    funext t
    have h := intervalIntegral.integral_Iic_sub_Iic
      (a := (0 : ℝ)) (b := t) hf.integrableOn hf.integrableOn
    dsimp [F]
    linarith
  have hcont : Continuous F := by
    rw [heq]
    exact (hf.continuous_primitive 0).add_const (F 0)
  have hbot : Tendsto F atBot (𝓝 0) :=
    tendsto_integral_Iic_zero (f := f) (μ := volume) tendsto_id
  have htop : Tendsto F atTop (𝓝 1) := by
    have htail : Tendsto (fun t : ℝ => ∫ x in Ioi t, f x) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    have hc : F = fun t => 1 - ∫ x in Ioi t, f x := by
      funext t
      have h := setIntegral_compl (s := Iic t) measurableSet_Iic hf
      rw [compl_Iic, hnf] at h
      dsimp [F]
      linarith
    rw [hc]
    simpa using htail.const_sub 1
  have hlo : ∃ t, F t ≤ ε := by
    obtain ⟨t, ht⟩ := (hbot.eventually (gt_mem_nhds hε)).exists
    exact ⟨t, ht.le⟩
  have hhi : ∃ t, ε ≤ F t := by
    obtain ⟨t, ht⟩ := (htop.eventually (lt_mem_nhds hε1)).exists
    exact ⟨t, ht.le⟩
  exact mem_range_of_exists_le_of_exists_ge hcont hlo hhi

end OMA.S_mo_297662.Proof

end Mass

section Counterexample

open MeasureTheory Set

namespace OMA.S_mo_297662.Proof

lemma scalar_kl_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ε * (-Real.log ε - 1) ≤ -ε * Real.log ε - (1 - ε) * Real.log (1 + ε) := by
  have hl := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ε)
  have hm := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1 - ε)
  nlinarith [sq_nonneg ε]

/-- No local quadratic L2 entropy remainder bound holds around any strictly
positive bounded density of finite entropy on the real line.  In particular,
the assumptions include smooth positive Gaussian-smoothed target densities;
the comparison densities here have finite entropy and finite cross-entropy.

`δ` bounds the *squared* L2 distance.  Quantifying over every positive `δ` is
equivalent to quantifying over every L2 neighbourhood.
-/
theorem no_local_quadratic_remainder {f : ℝ → ℝ} {M : ℝ}
    (hf : Integrable f) (hnf : ∫ x, f x = 1)
    (hfpos : ∀ x, 0 < f x) (hM : 0 < M) (hbound : ∀ x, f x ≤ M)
    (hff : Integrable (fun x => f x * Real.log (f x)))
    (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ,
      Integrable g ∧ (∀ x, 0 < g x) ∧ (∫ x, g x = 1) ∧
      Integrable (fun x => g x * Real.log (g x)) ∧
      Integrable (fun x => f x * Real.log (g x)) ∧
      Integrable (fun x => f x * Real.log (f x / g x)) ∧
      Integrable (fun x => (f x - g x)^2) ∧
      sqdist volume f g < δ ∧ C * sqdist volume f g < |remainder volume f g| := by
  let ε : ℝ := min (1 / 2) (min (δ / (2 * M)) (Real.exp (-(C * M + 2))))
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min (by norm_num) (lt_min (div_pos hδ (mul_pos (by norm_num) hM))
      (Real.exp_pos _))
  have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
  have hε1 : ε < 1 := by linarith
  have hεδ : ε ≤ δ / (2 * M) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hεexp : ε ≤ Real.exp (-(C * M + 2)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hlog : Real.log ε ≤ -(C * M + 2) := by
    have h := Real.log_le_log hε hεexp
    simpa only [Real.log_exp] using h
  obtain ⟨t, hmass⟩ := exists_halfline_mass hf hnf hε hε1
  let g := perturb f (Iic t) ε
  have hg : Integrable g := perturb_integrable hf measurableSet_Iic ε
  have hgpos : ∀ x, 0 < g x := perturb_pos hfpos hε
  have hng : ∫ x, g x = 1 := perturb_normalized hf measurableSet_Iic hnf hmass
  have hgg : Integrable (fun x => g x * Real.log (g x)) :=
    perturb_entropy_integrable hf hff measurableSet_Iic hε
  have hfg : Integrable (fun x => f x * Real.log (g x)) :=
    perturb_cross_integrable hf hff measurableSet_Iic hε
  have hk : Integrable (fun x => f x * Real.log (f x / g x)) :=
    perturb_kl_integrable hf hfpos measurableSet_Iic hε
  have hfb : ∀ x, 0 ≤ f x ∧ f x ≤ M := fun x => ⟨(hfpos x).le, hbound x⟩
  have hs : Integrable (fun x => (f x - g x)^2) :=
    perturb_sqdist_integrable hf hfb measurableSet_Iic
  have hdist := perturb_sqdist_le hf hfb measurableSet_Iic hnf hmass
  change sqdist volume f g ≤ M * ε * (1 - ε) at hdist
  have hdist' : sqdist volume f g ≤ M * ε := by
    nlinarith [mul_pos hM hε]
  have hsmall : sqdist volume f g < δ := by
    have hmul := mul_le_mul_of_nonneg_left hεδ hM.le
    have heq : M * (δ / (2 * M)) = δ / 2 := by field_simp
    rw [heq] at hmul
    linarith
  have hkl := perturb_kl hf hfpos measurableSet_Iic hnf hmass hε
  change kl volume f g = _ at hkl
  have hlarge : C * (M * ε) < kl volume f g := by
    rw [hkl]
    have hlower := scalar_kl_lower hε hε1
    have hmul := mul_le_mul_of_nonneg_left hlog hε.le
    nlinarith
  have hzero : ∀ᵐ x, g x = 0 → f x = 0 :=
    Filter.Eventually.of_forall (fun x hx => False.elim ((ne_of_gt (hgpos x)) hx))
  have hrem := remainder_eq_neg_kl hf hg hnf hng hff hgg hfg hzero
  refine ⟨g, hg, hgpos, hng, hgg, hfg, hk, hs, hsmall, ?_⟩
  rw [hrem, abs_neg]
  exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdist' hC) hlarge).trans_le
    (le_abs_self _)

end OMA.S_mo_297662.Proof

end Counterexample

section Gaussian

open MeasureTheory Set ProbabilityTheory
open scoped Convolution NNReal

namespace OMA.S_mo_297662.Proof

lemma abs_mul_log_le {u : ℝ} (hu : 0 < u) :
    |u * Real.log u| ≤ u^2 + 2 * Real.sqrt u := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hs2 : (Real.sqrt u)^2 = u := Real.sq_sqrt hu.le
  have hl := Real.log_le_sub_one_of_pos hu
  have hl' := mul_le_mul_of_nonneg_left hl hu.le
  have hli := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv, Real.log_sqrt hu.le] at hli
  have hli' := mul_le_mul_of_nonneg_left hli (show 0 ≤ 2 * u by positivity)
  have hid : (2 * u) * ((Real.sqrt u)⁻¹ - 1) = 2 * Real.sqrt u - 2 * u := by
    field_simp
    nlinarith
  rw [hid] at hli'
  apply abs_le.2
  constructor <;> nlinarith [sq_nonneg u, Real.sqrt_nonneg u]

/-- A Gaussian upper envelope ensures finite (absolute) differential entropy. -/
lemma entropy_integrable_of_gaussian_bound {f : ℝ → ℝ} {B b : ℝ}
    (hf : Integrable f) (hfpos : ∀ x, 0 < f x) (hB : 0 < B) (hb : 0 < b)
    (hbound : ∀ x, f x ≤ B * Real.exp (-b * x^2)) :
    Integrable (fun x => f x * Real.log (f x)) := by
  have hfB : ∀ x, f x ≤ B := by
    intro x
    have he : Real.exp (-b * x^2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    exact (hbound x).trans (by nlinarith)
  have hf2 : Integrable (fun x => (f x)^2) :=
    (hf.const_mul B).mono_nonneg (hf.aestronglyMeasurable.pow 2)
      (Filter.Eventually.of_forall (fun x => sq_nonneg (f x)))
      (Filter.Eventually.of_forall (fun x => by
        nlinarith [mul_le_mul_of_nonneg_left (hfB x) (hfpos x).le]))
  have hmajor : Integrable (fun x : ℝ => Real.sqrt B * Real.exp (-(b / 2) * x^2)) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < b / 2)).const_mul (Real.sqrt B)
  have hsqrt : Integrable (fun x => Real.sqrt (f x)) := by
    apply hmajor.mono_nonneg (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun x => Real.sqrt_nonneg (f x)))
    apply Filter.Eventually.of_forall
    intro x
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    have he : (Real.sqrt B * Real.exp (-(b / 2) * x^2))^2 =
        B * Real.exp (-b * x^2) := by
      rw [mul_pow, Real.sq_sqrt hB.le, ← Real.exp_nat_mul]
      congr 2
      ring
    rw [he]
    exact hbound x
  apply (hf2.add (hsqrt.const_mul 2)).mono'
    (hf.aestronglyMeasurable.mul hf.aemeasurable.log.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun x => by
    simpa only [Real.norm_eq_abs, Pi.add_apply, Pi.mul_apply] using abs_mul_log_le (hfpos x))

lemma gaussian_kernel_upper {b c R x y : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hy : |y| ≤ R) :
    c * Real.exp (-b * (x - y)^2) ≤
      c * Real.exp (b * R^2) * Real.exp (-(b / 2) * x^2) := by
  have hy2 : y^2 ≤ R^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg y) ((abs_nonneg y).trans hy)).2 hy
  have he : -b * (x - y)^2 ≤ b * R^2 - (b / 2) * x^2 := by
    nlinarith [sq_nonneg (x - 2 * y), mul_nonneg hb.le (sub_nonneg.mpr hy2),
      mul_nonneg hb.le (sq_nonneg (x - 2 * y))]
  have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hc
  have heq : Real.exp (b * R^2 - (b / 2) * x^2) =
      Real.exp (b * R^2) * Real.exp (-(b / 2) * x^2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq] at h
  simpa only [mul_assoc] using h

lemma gaussian_kernel_lower {b c R x y : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hy : |y| ≤ R) :
    c * Real.exp (-2 * b * (x^2 + R^2)) ≤ c * Real.exp (-b * (x - y)^2) := by
  have hy2 : y^2 ≤ R^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg y) ((abs_nonneg y).trans hy)).2 hy
  have he : -2 * b * (x^2 + R^2) ≤ -b * (x - y)^2 := by
    nlinarith [mul_nonneg hb.le (sq_nonneg (x + y)),
      mul_nonneg hb.le (sub_nonneg.mpr hy2)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hc

/-- Convolution with a nondegenerate centered Gaussian has positive density,
unit mass, a finite global upper bound, and finite absolute entropy whenever
the original probability density has bounded support. -/
theorem gaussian_convolution_admissible {p : ℝ → ℝ} {R : ℝ} {v : ℝ≥0}
    (hp : Integrable p) (hppos : ∀ᵐ x, 0 ≤ p x) (hpone : ∫ x, p x = 1)
    (hsupport : ∀ᵐ x, R < |x| → p x = 0) (hv : v ≠ 0) :
    let f := p ⋆ gaussianPDFReal 0 v
    Integrable f ∧ (∫ x, f x = 1) ∧ (∀ x, 0 < f x) ∧
      (∃ M : ℝ, 0 < M ∧ (∀ x, f x ≤ M)) ∧
      Integrable (fun x => f x * Real.log (f x)) := by
  let c : ℝ := (Real.sqrt (2 * Real.pi * v))⁻¹
  let b : ℝ := (2 * (v : ℝ))⁻¹
  have hvpos : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hpdf : gaussianPDFReal 0 v = fun z => c * Real.exp (-b * z^2) := by
    funext z
    simp only [gaussianPDFReal, sub_zero, c, b]
    congr 2
    ring
  have hpdfc : ∀ z, gaussianPDFReal 0 v z ≤ c := by
    intro z
    rw [hpdf]
    have he : Real.exp (-b * z^2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg z])
    nlinarith
  let f := p ⋆ gaussianPDFReal 0 v
  have hf : Integrable f := hp.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_gaussianPDFReal 0 v)
  have hfnorm : ∫ x, f x = 1 := by
    rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hp
      (integrable_gaussianPDFReal 0 v), hpone, integral_gaussianPDFReal_eq_one 0 hv]
    simp
  have hint : ∀ x : ℝ, Integrable (fun y => p y * gaussianPDFReal 0 v (x - y)) := by
    intro x
    apply (hp.mul_const c).mono_nonneg
      (hp.aestronglyMeasurable.mul
        (((measurable_gaussianPDFReal 0 v).comp (measurable_const.sub measurable_id)).aestronglyMeasurable))
      (hppos.mono (fun y hy => mul_nonneg hy (gaussianPDFReal_nonneg _ _ _)))
    exact hppos.mono (fun y hy => mul_le_mul_of_nonneg_left (hpdfc _) hy)
  have hfpos : ∀ x, 0 < f x := by
    intro x
    let a : ℝ := c * Real.exp (-2 * b * (x^2 + R^2))
    have ha : 0 < a := mul_pos hc (Real.exp_pos _)
    have hle : a ≤ f x := by
      have hpoint : ∀ᵐ y, p y * a ≤ p y * gaussianPDFReal 0 v (x - y) := by
        filter_upwards [hppos, hsupport] with y hpy hsy
        by_cases hy : |y| ≤ R
        · rw [hpdf]
          exact mul_le_mul_of_nonneg_left (gaussian_kernel_lower hb hc.le hy) hpy
        · simp [hsy (lt_of_not_ge hy)]
      have h := integral_mono_ae (hp.mul_const a) (hint x) hpoint
      rw [integral_mul_const, hpone, one_mul] at h
      exact h
    exact ha.trans_le hle
  let B : ℝ := c * Real.exp (b * R^2)
  have hB : 0 < B := mul_pos hc (Real.exp_pos _)
  have hbound : ∀ x, f x ≤ B * Real.exp (-(b / 2) * x^2) := by
    intro x
    let a : ℝ := B * Real.exp (-(b / 2) * x^2)
    have hpoint : ∀ᵐ y, p y * gaussianPDFReal 0 v (x - y) ≤ p y * a := by
      filter_upwards [hppos, hsupport] with y hpy hsy
      by_cases hy : |y| ≤ R
      · rw [hpdf]
        exact mul_le_mul_of_nonneg_left (gaussian_kernel_upper hb hc.le hy) hpy
      · simp [hsy (lt_of_not_ge hy)]
    have h := integral_mono_ae (hint x) (hp.mul_const a) hpoint
    rw [integral_mul_const, hpone, one_mul] at h
    exact h
  refine ⟨hf, hfnorm, hfpos, ⟨B, hB, ?_⟩,
    entropy_integrable_of_gaussian_bound hf hfpos hB (by linarith : 0 < b / 2) hbound⟩
  intro x
  have he : Real.exp (-(b / 2) * x^2) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  exact (hbound x).trans (by nlinarith)

/-- Translation gives the same conclusion for every Gaussian mean. -/
theorem gaussian_convolution_admissible_any_mean {p : ℝ → ℝ} {R : ℝ} {v : ℝ≥0}
    (hp : Integrable p) (hppos : ∀ᵐ x, 0 ≤ p x) (hpone : ∫ x, p x = 1)
    (hsupport : ∀ᵐ x, R < |x| → p x = 0) (hv : v ≠ 0) (m : ℝ) :
    let f := p ⋆ gaussianPDFReal m v
    Integrable f ∧ (∫ x, f x = 1) ∧ (∀ x, 0 < f x) ∧
      (∃ M : ℝ, 0 < M ∧ (∀ x, f x ≤ M)) ∧
      Integrable (fun x => f x * Real.log (f x)) := by
  obtain ⟨hf, hnorm, hpos, ⟨M, hM, hbound⟩, hent⟩ :=
    gaussian_convolution_admissible hp hppos hpone hsupport hv
  have heq : p ⋆ gaussianPDFReal m v = fun x => (p ⋆ gaussianPDFReal 0 v) (x - m) := by
    funext x
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, gaussianPDFReal, sub_zero]
    congr 4
    ring
  rw [heq]
  refine ⟨hf.comp_sub_right m, ?_, (fun x => hpos (x - m)),
    ⟨M, hM, fun x => hbound (x - m)⟩, hent.comp_sub_right m⟩
  rw [integral_sub_right_eq_self, hnorm]

/-- The Gaussian smoothing assumption in the original question does not
imply a local quadratic entropy remainder bound. -/
theorem gaussian_convolution_no_local_quadratic_remainder
    {p : ℝ → ℝ} {R : ℝ} {v : ℝ≥0}
    (hp : Integrable p) (hppos : ∀ᵐ x, 0 ≤ p x) (hpone : ∫ x, p x = 1)
    (hsupport : ∀ᵐ x, R < |x| → p x = 0) (hv : v ≠ 0) (m : ℝ)
    (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    let f := p ⋆ gaussianPDFReal m v
    ∃ g : ℝ → ℝ,
      Integrable g ∧ (∀ x, 0 < g x) ∧ (∫ x, g x = 1) ∧
      Integrable (fun x => g x * Real.log (g x)) ∧
      Integrable (fun x => f x * Real.log (g x)) ∧
      Integrable (fun x => f x * Real.log (f x / g x)) ∧
      Integrable (fun x => (f x - g x)^2) ∧
      sqdist volume f g < δ ∧ C * sqdist volume f g < |remainder volume f g| := by
  obtain ⟨hf, hnorm, hpos, ⟨M, hM, hbound⟩, hent⟩ :=
    gaussian_convolution_admissible_any_mean hp hppos hpone hsupport hv m
  exact no_local_quadratic_remainder hf hnorm hpos hM hbound hent C δ hC hδ

end OMA.S_mo_297662.Proof

end Gaussian

section Main

open MeasureTheory Set Filter
open scoped Topology Convolution NNReal

namespace OMA.S_mo_297662.Proof

/-- A single sequence tends to the target in L2, while its entropy remainder
fails every eventual quadratic bound. -/
theorem exists_bad_sequence {f : ℝ → ℝ} {M : ℝ}
    (hf : Integrable f) (hnf : ∫ x, f x = 1)
    (hfpos : ∀ x, 0 < f x) (hM : 0 < M) (hbound : ∀ x, f x ≤ M)
    (hff : Integrable (fun x => f x * Real.log (f x))) :
    ∃ g : ℕ → ℝ → ℝ,
      (∀ n, Comparison f (g n)) ∧
      Tendsto (fun n => sqdist volume f (g n)) atTop (𝓝 0) ∧
      ∀ C : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        C * sqdist volume f (g n) < |remainder volume f (g n)| := by
  have hex : ∀ n : ℕ, ∃ g : ℝ → ℝ, Comparison f g ∧
      sqdist volume f g < 1 / ((n : ℝ) + 1) ∧
      (n : ℝ) * sqdist volume f g < |remainder volume f g| := by
    intro n
    obtain ⟨g, hg, hpos, hng, hgg, hfg, hk, hs, hd, hr⟩ :=
      no_local_quadratic_remainder hf hnf hfpos hM hbound hff
        n (1 / ((n : ℝ) + 1)) (Nat.cast_nonneg n) (by positivity)
    exact ⟨g, ⟨hg, hpos, hng, hgg, hfg, hk, hs⟩, hd, hr⟩
  choose g hg hd hr using hex
  refine ⟨g, hg, ?_, ?_⟩
  · exact squeeze_zero
      (fun n => integral_nonneg (fun x => sq_nonneg (f x - g n x)))
      (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  · intro C N
    obtain ⟨K, hK⟩ := exists_nat_ge C
    refine ⟨max N K, le_max_left _ _, ?_⟩
    have hCK : C ≤ (max N K : ℕ) := hK.trans (by exact_mod_cast le_max_right N K)
    have hD : 0 ≤ sqdist volume f (g (max N K)) :=
      integral_nonneg (fun x => sq_nonneg (f x - g (max N K) x))
    exact (mul_le_mul_of_nonneg_right hCK hD).trans_lt (hr (max N K))

/-- The sequence counterexample applies to precisely the Gaussian-convolution
target class mentioned in MathOverflow question 297662.  Compact support is
expressed by the equivalent bounded-support condition on the real line,
and the density conditions and support condition are allowed almost everywhere.
-/
theorem gaussian_convolution_bad_sequence
    {p : ℝ → ℝ} {R : ℝ} {v : ℝ≥0}
    (hp : Integrable p) (hppos : ∀ᵐ x, 0 ≤ p x) (hpone : ∫ x, p x = 1)
    (hsupport : ∀ᵐ x, R < |x| → p x = 0) (hv : v ≠ 0) (m : ℝ) :
    let f := p ⋆ ProbabilityTheory.gaussianPDFReal m v
    ∃ g : ℕ → ℝ → ℝ,
      (∀ n, Comparison f (g n)) ∧
      Tendsto (fun n => sqdist volume f (g n)) atTop (𝓝 0) ∧
      ∀ C : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        C * sqdist volume f (g n) < |remainder volume f (g n)| := by
  obtain ⟨hf, hnorm, hpos, ⟨M, hM, hbound⟩, hent⟩ :=
    gaussian_convolution_admissible_any_mean hp hppos hpone hsupport hv m
  exact exists_bad_sequence hf hnorm hpos hM hbound hent

end OMA.S_mo_297662.Proof

end Main


open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_297662.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g hf hg hnf hng hff hgg hfg hs hpos
    have hzero : ∀ᵐ x, g x = 0 → f x = 0 := by
      filter_upwards [hpos] with x hx hzero
      exact False.elim ((ne_of_gt hx.2) hzero)
    exact ⟨OMA.S_mo_297662.Proof.remainder_eq_neg_kl hf hg hnf hng hff hgg hfg hzero,
      OMA.S_mo_297662.Proof.remainder_le_chiSquared hf hg hnf hng hff hgg hfg hs hpos⟩
  · intro f g m hm hf hg hnf hng hff hgg hfg hs hpos
    exact OMA.S_mo_297662.Proof.remainder_le_of_lower_bound_on_support
      hm hf hg hnf hng hff hgg hfg hs hpos
  · intro p R v m hp hppos hpone hsupport hv
    exact OMA.S_mo_297662.Proof.gaussian_convolution_bad_sequence
      hp hppos hpone hsupport hv m
