import OMAStatements.S_mo_428237
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Complete proof of the literal registered statement for MathOverflow 428237.
The action integral, global minimization, uniqueness, smooth nonconstant family,
and all calculus bridges are proved below. Supplemental reconstruction lemmas
are stated with their explicit regularity and Euler--Lagrange hypotheses. -/

noncomputable section

section Action

/-!
# MO 428237: a genuine global-minimizer obstruction to identifying the drift

The action below is exactly the action displayed in the question.  Every constant
drift has the same unique straight-line minimizer, for every pair of endpoints and
every positive time interval.  The proof uses the fundamental theorem of calculus
and an exact nonnegative action-gap identity.
-/

open Set MeasureTheory
open scoped Interval

namespace OMA.S_mo_428237

noncomputable section

theorem line_hasDerivAt (a b x₀ x₁ t : ℝ) :
    HasDerivAt (line a b x₀ x₁) ((x₁ - x₀) / (b - a)) t := by
  change HasDerivAt (fun y : ℝ => x₀ + (y - a) * ((x₁ - x₀) / (b - a))) _ t
  simpa only [one_mul, id_eq] using
    ((((hasDerivAt_id t).sub_const a).mul_const ((x₁ - x₀) / (b - a))).const_add x₀)

theorem deriv_line (a b x₀ x₁ : ℝ) :
    deriv (line a b x₀ x₁) = fun _ => (x₁ - x₀) / (b - a) := by
  funext t
  exact (line_hasDerivAt a b x₀ x₁ t).deriv

theorem contDiff_line (a b x₀ x₁ : ℝ) : ContDiff ℝ 1 (line a b x₀ x₁) := by
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul contDiff_const)

@[simp] theorem line_start (a b x₀ x₁ : ℝ) : line a b x₀ x₁ a = x₀ := by
  simp [line]

theorem line_end {a b : ℝ} (hab : a < b) (x₀ x₁ : ℝ) :
    line a b x₀ x₁ b = x₁ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  simp [line, mul_div_cancel₀ _ hba]

theorem integral_centered_deriv {a b x₀ x₁ : ℝ} (hab : a < b)
    {z : ℝ → ℝ} (hz : ContDiff ℝ 1 z) (ha : z a = x₀) (hb : z b = x₁) :
    (∫ t in a..b, deriv z t - (x₁ - x₀) / (b - a)) = 0 := by
  have hdz : IntervalIntegrable (deriv z) volume a b :=
    hz.continuous_deriv_one.intervalIntegrable a b
  have hftc : (∫ t in a..b, deriv z t) = x₁ - x₀ := by
    simpa [ha, hb] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hz.differentiable (by simp) t).hasDerivAt) hdz
  rw [intervalIntegral.integral_sub hdz intervalIntegrable_const, hftc,
    intervalIntegral.integral_const]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  simp only [smul_eq_mul]
  field_simp
  ring

theorem constant_action_eq {a b x₀ x₁ : ℝ} (hab : a < b) (σ c : ℝ)
    {z : ℝ → ℝ} (hz : ContDiff ℝ 1 z) (ha : z a = x₀) (hb : z b = x₁) :
    action σ a b (fun _ => c) z =
      (b - a) * (c - (x₁ - x₀) / (b - a)) ^ 2 / σ ^ 2 +
        (∫ t in a..b, (deriv z t - (x₁ - x₀) / (b - a)) ^ 2) / σ ^ 2 := by
  let m := (x₁ - x₀) / (b - a)
  have hc : Continuous (fun t => deriv z t - m) :=
    hz.continuous_deriv_one.sub continuous_const
  have hs : IntervalIntegrable (fun t => (deriv z t - m) ^ 2) volume a b :=
    (hc.pow 2).intervalIntegrable a b
  have hl : IntervalIntegrable (fun t => 2 * (c - m) * (deriv z t - m)) volume a b :=
    (continuous_const.mul hc).intervalIntegrable a b
  have he : (∫ t in a..b, deriv z t - m) = 0 :=
    integral_centered_deriv hab hz ha hb
  change (∫ t in a..b, ((c - deriv z t) ^ 2 / σ ^ 2 - deriv (fun _ : ℝ => c) (z t))) = _
  simp only [deriv_const, sub_zero]
  have hexpand : (fun t => (c - deriv z t) ^ 2) =
      fun t => (deriv z t - m) ^ 2 - 2 * (c - m) * (deriv z t - m) + (c - m) ^ 2 := by
    funext t
    ring
  rw [intervalIntegral.integral_div, hexpand,
    intervalIntegral.integral_add (hs.sub hl) intervalIntegrable_const,
    intervalIntegral.integral_sub hs hl, intervalIntegral.integral_const_mul, he,
    intervalIntegral.integral_const]
  simp only [mul_zero, sub_zero, smul_eq_mul]
  dsimp [m]
  ring

theorem action_line (σ a b x₀ x₁ c : ℝ) :
    action σ a b (fun _ => c) (line a b x₀ x₁) =
      (b - a) * (c - (x₁ - x₀) / (b - a)) ^ 2 / σ ^ 2 := by
  simp [action, deriv_line, intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc]

theorem constant_action_gap {a b x₀ x₁ : ℝ} (hab : a < b) (σ c : ℝ)
    {z : ℝ → ℝ} (hz : ContDiff ℝ 1 z) (ha : z a = x₀) (hb : z b = x₁) :
    action σ a b (fun _ => c) z -
      action σ a b (fun _ => c) (line a b x₀ x₁) =
        (∫ t in a..b, (deriv z t - (x₁ - x₀) / (b - a)) ^ 2) / σ ^ 2 := by
  rw [constant_action_eq hab σ c hz ha hb, action_line]
  ring

theorem line_minimizes_constant_action {a b x₀ x₁ : ℝ} (hab : a < b) (σ c : ℝ)
    {z : ℝ → ℝ} (hz : ContDiff ℝ 1 z) (ha : z a = x₀) (hb : z b = x₁) :
    action σ a b (fun _ => c) (line a b x₀ x₁) ≤ action σ a b (fun _ => c) z := by
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le
    (fun t => sq_nonneg (deriv z t - (x₁ - x₀) / (b - a)))
  have hg := constant_action_gap hab σ c hz ha hb
  have hd := div_nonneg hn (sq_nonneg σ)
  linarith

theorem eqOn_line_of_constant_action_eq {a b x₀ x₁ σ c : ℝ}
    (hab : a < b) (hσ : σ ≠ 0) {z : ℝ → ℝ} (hz : ContDiff ℝ 1 z)
    (ha : z a = x₀) (hb : z b = x₁)
    (he : action σ a b (fun _ => c) z =
      action σ a b (fun _ => c) (line a b x₀ x₁)) :
    EqOn z (line a b x₀ x₁) (Icc a b) := by
  let m := (x₁ - x₀) / (b - a)
  have hg := constant_action_gap hab σ c hz ha hb
  rw [he, sub_self] at hg
  have hi : (∫ t in a..b, (deriv z t - m) ^ 2) = 0 := by
    have hdiv : (∫ t in a..b, (deriv z t - m) ^ 2) / σ ^ 2 = 0 := hg.symm
    exact (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero 2 hσ)
  have hc : Continuous (fun t => (deriv z t - m) ^ 2) :=
    (hz.continuous_deriv_one.sub continuous_const).pow 2
  have hae : (fun t => (deriv z t - m) ^ 2) =ᵐ[volume.restrict (Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
      (Filter.Eventually.of_forall (fun t => sq_nonneg (deriv z t - m)))
      (hc.intervalIntegrable a b)).mp hi
  have hpt := Measure.eqOn_Ioc_of_ae_eq volume hae hc.continuousOn continuousOn_const
  have hder : ∀ t ∈ Ioc a b, deriv z t = m := by
    intro t ht
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hpt ht))
  intro t ht
  have hftc : (t - a) * m = z t - x₀ := by
    simpa [ha, intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hz.continuous.continuousOn
        (fun s hs => by
          have hsm := hder s ⟨hs.1, hs.2.le.trans ht.2⟩
          simpa [hsm] using (hz.differentiable (by simp) s).hasDerivAt)
        (intervalIntegrable_const (c := m))
  change z t = x₀ + (t - a) * m
  linarith

theorem line_isGlobalMinimizer {a b : ℝ} (hab : a < b) (σ c x₀ x₁ : ℝ) :
    IsGlobalMinimizer σ a b x₀ x₁ (fun _ => c) (line a b x₀ x₁) := by
  refine ⟨contDiff_line a b x₀ x₁, line_start a b x₀ x₁, line_end hab x₀ x₁, ?_⟩
  intro w hw hwa hwb
  exact line_minimizes_constant_action hab σ c hw hwa hwb

theorem globalMinimizer_eq_line {a b σ x₀ x₁ c : ℝ} (hab : a < b) (hσ : σ ≠ 0)
    {z : ℝ → ℝ} (hz : IsGlobalMinimizer σ a b x₀ x₁ (fun _ => c) z) :
    EqOn z (line a b x₀ x₁) (Icc a b) := by
  rcases hz with ⟨hc, ha, hb, hmin⟩
  apply eqOn_line_of_constant_action_eq hab hσ hc ha hb
  exact le_antisymm
    (hmin _ (contDiff_line a b x₀ x₁) (line_start a b x₀ x₁) (line_end hab x₀ x₁))
    (line_minimizes_constant_action hab σ c hc ha hb)

/-- The boundary term for two drifts whose effective potentials differ by a constant. -/
theorem action_eq_of_potential_shift (σ a b K : ℝ) (hσ : σ ≠ 0)
    {f g H z : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hH : ∀ x, HasDerivAt H (f x - g x) x)
    (hp : ∀ x, f x ^ 2 - σ ^ 2 * deriv f x =
      g x ^ 2 - σ ^ 2 * deriv g x + K) (hz : ContDiff ℝ 1 z) :
    action σ a b f z = action σ a b g z +
      (K * (b - a) - 2 * (H (z b) - H (z a))) / σ ^ 2 := by
  have hdz := hz.continuous_deriv_one
  have hfg : Continuous (fun t => f (z t) - g (z t)) :=
    (hf.continuous.comp hz.continuous).sub (hg.continuous.comp hz.continuous)
  have hprod : Continuous (fun t => (f (z t) - g (z t)) * deriv z t) := hfg.mul hdz
  have hftc : (∫ t in a..b, (f (z t) - g (z t)) * deriv z t) =
      H (z b) - H (z a) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hH (z t)).comp t (hz.differentiable (by simp) t).hasDerivAt)
      (hprod.intervalIntegrable a b)
  have hbase : Continuous (fun t =>
      (g (z t) - deriv z t) ^ 2 / σ ^ 2 - deriv g (z t)) :=
    (((hg.continuous.comp hz.continuous).sub hdz).pow 2 |>.div_const _).sub
      (hg.continuous_deriv_one.comp hz.continuous)
  have hcorr : Continuous (fun t =>
      (K - 2 * ((f (z t) - g (z t)) * deriv z t)) / σ ^ 2) :=
    (continuous_const.sub (continuous_const.mul hprod)).div_const _
  have htwo : IntervalIntegrable
      (fun t => 2 * ((f (z t) - g (z t)) * deriv z t)) volume a b :=
    (continuous_const.mul hprod).intervalIntegrable a b
  have halg : ∀ t, ((f (z t) - deriv z t) ^ 2 / σ ^ 2 - deriv f (z t)) =
      ((g (z t) - deriv z t) ^ 2 / σ ^ 2 - deriv g (z t)) +
        (K - 2 * ((f (z t) - g (z t)) * deriv z t)) / σ ^ 2 := by
    intro t
    have ht := hp (z t)
    field_simp
    nlinarith
  unfold action
  simp_rw [halg]
  rw [intervalIntegral.integral_add (hbase.intervalIntegrable a b)
    (hcorr.intervalIntegrable a b), intervalIntegral.integral_div,
    intervalIntegral.integral_sub (intervalIntegrable_const (c := K)) htwo,
    intervalIntegral.integral_const_mul, hftc, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- Effective potentials differing by a constant give exactly the same ordering
of all actions between fixed endpoints. -/
theorem action_le_iff_of_potential_shift (σ a b K : ℝ) (hσ : σ ≠ 0)
    {f g H z w : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hH : ∀ x, HasDerivAt H (f x - g x) x)
    (hp : ∀ x, f x ^ 2 - σ ^ 2 * deriv f x =
      g x ^ 2 - σ ^ 2 * deriv g x + K)
    (hz : ContDiff ℝ 1 z) (hw : ContDiff ℝ 1 w)
    (ha : z a = w a) (hb : z b = w b) :
    action σ a b f z ≤ action σ a b f w ↔ action σ a b g z ≤ action σ a b g w := by
  rw [action_eq_of_potential_shift σ a b K hσ hf hg hH hp hz,
    action_eq_of_potential_shift σ a b K hσ hf hg hH hp hw, ha, hb]
  exact add_le_add_iff_right _

theorem isGlobalMinimizer_iff_of_potential_shift (σ a b x₀ x₁ K : ℝ) (hσ : σ ≠ 0)
    {f g H z : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hH : ∀ x, HasDerivAt H (f x - g x) x)
    (hp : ∀ x, f x ^ 2 - σ ^ 2 * deriv f x =
      g x ^ 2 - σ ^ 2 * deriv g x + K) :
    IsGlobalMinimizer σ a b x₀ x₁ f z ↔ IsGlobalMinimizer σ a b x₀ x₁ g z := by
  constructor
  · rintro ⟨hz, ha, hb, hmin⟩
    refine ⟨hz, ha, hb, ?_⟩
    intro w hw hwa hwb
    exact (action_le_iff_of_potential_shift σ a b K hσ hf hg hH hp hz hw
      (ha.trans hwa.symm) (hb.trans hwb.symm)).mp (hmin w hw hwa hwb)
  · rintro ⟨hz, ha, hb, hmin⟩
    refine ⟨hz, ha, hb, ?_⟩
    intro w hw hwa hwb
    exact (action_le_iff_of_potential_shift σ a b K hσ hf hg hH hp hz hw
      (ha.trans hwa.symm) (hb.trans hwb.symm)).mpr (hmin w hw hwa hwb)

theorem constant_drifts_same_minimizers (σ a b x₀ x₁ c d : ℝ) (hσ : σ ≠ 0)
    (z : ℝ → ℝ) :
    IsGlobalMinimizer σ a b x₀ x₁ (fun _ => c) z ↔
      IsGlobalMinimizer σ a b x₀ x₁ (fun _ => d) z := by
  apply isGlobalMinimizer_iff_of_potential_shift σ a b x₀ x₁ (c ^ 2 - d ^ 2)
    hσ contDiff_const contDiff_const (H := fun x => (c - d) * x)
  · intro x
    simpa only [mul_one, id_eq] using (hasDerivAt_id x).const_mul (c - d)
  · intro x
    simp only [deriv_const, mul_zero, sub_zero]
    ring

/-- Even the full collection of fixed-endpoint minimizing paths cannot identify
the drift: an injectively parametrized real family has exactly the same data. -/
theorem constant_family_indistinguishable (σ : ℝ) (hσ : σ ≠ 0) :
    ∃ F : ℝ → ℝ → ℝ, Function.Injective F ∧
      ∀ c d a b x₀ x₁ : ℝ, ∀ z : ℝ → ℝ,
        IsGlobalMinimizer σ a b x₀ x₁ (F c) z ↔
          IsGlobalMinimizer σ a b x₀ x₁ (F d) z := by
  refine ⟨fun c _ => c, ?_, ?_⟩
  · intro c d h
    exact congrFun h 0
  · intro c d a b x₀ x₁ z
    exact constant_drifts_same_minimizers σ a b x₀ x₁ c d hσ z

end

end OMA.S_mo_428237

end Action

section Riccati

/-!
Calculus identities for the inverse variational problem in MO 428237.
The Lagrangian in the question has the term `-f'`, so its effective
potential is `f^2 - σ^2 f'`; the displayed Euler--Lagrange equation in
the source has the opposite sign on its second derivative term.
-/


namespace OMA.S_mo_428237

def effectivePotential (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x ^ 2 - σ ^ 2 * deriv f x

theorem hasDerivAt_logarithmicDrift (σ : ℝ) {u : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x)
    (hu' : DifferentiableAt ℝ (deriv u) x) (hux : u x ≠ 0) :
    HasDerivAt (logarithmicDrift σ u)
      ((-σ ^ 2 * deriv (deriv u) x * u x + σ ^ 2 * deriv u x ^ 2) /
        u x ^ 2) x := by
  have h := (hu'.hasDerivAt.const_mul (-σ ^ 2)).fun_div hu.hasDerivAt hux
  convert h using 1 <;> first | rfl | ring

theorem effectivePotential_logarithmicDrift (σ : ℝ) {u : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x)
    (hu' : DifferentiableAt ℝ (deriv u) x) (hux : u x ≠ 0) :
    effectivePotential σ (logarithmicDrift σ u) x =
      σ ^ 4 * deriv (deriv u) x / u x := by
  unfold effectivePotential
  rw [(hasDerivAt_logarithmicDrift σ hu hu' hux).deriv]
  unfold logarithmicDrift
  field_simp
  <;> ring

theorem riccati_iff_linear (σ Q : ℝ) (hσ : σ ≠ 0)
    {u : ℝ → ℝ} {x : ℝ} (hu : DifferentiableAt ℝ u x)
    (hu' : DifferentiableAt ℝ (deriv u) x) (hux : u x ≠ 0) :
    effectivePotential σ (logarithmicDrift σ u) x = Q ↔
      deriv (deriv u) x = Q / σ ^ 4 * u x := by
  rw [effectivePotential_logarithmicDrift σ hu hu' hux]
  constructor
  · intro h
    field_simp at h ⊢
    nlinarith
  · intro h
    rw [h]
    field_simp

theorem positive_transform_recovers_drift (σ : ℝ) (hσ : σ ≠ 0)
    {F f : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (f x) x) :
    let u : ℝ → ℝ := fun x => Real.exp (-F x / σ ^ 2)
    (∀ x, 0 < u x) ∧ logarithmicDrift σ u = f := by
  dsimp only
  refine ⟨fun x => Real.exp_pos _, ?_⟩
  funext x
  have hd := ((hF x).neg.div_const (σ ^ 2)).exp
  change HasDerivAt (fun x => Real.exp (-F x / σ ^ 2))
    (Real.exp (-F x / σ ^ 2) * (-f x / σ ^ 2)) x at hd
  unfold logarithmicDrift
  rw [hd.deriv]
  field_simp

/-- The spatial derivative of the effective potential, with the sign
    dictated by the actual Lagrangian in the source. -/
theorem hasDerivAt_effectivePotential (σ : ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ (deriv f) x) :
    HasDerivAt (effectivePotential σ f)
      (2 * f x * deriv f x - σ ^ 2 * deriv (deriv f) x) x := by
  convert (hf.hasDerivAt.pow 2).sub (hf'.hasDerivAt.const_mul (σ ^ 2)) using 1
    <;> first | rfl | ring

/-- The two sides of the Euler--Lagrange equation for the displayed
    Lagrangian agree exactly when the acceleration has the corrected sign. -/
theorem euler_lagrange_algebra (σ f fp fpp v acceleration : ℝ) (hσ : σ ≠ 0) :
    2 * (acceleration - fp * v) / σ ^ 2 =
      2 * (f - v) * fp / σ ^ 2 - fpp ↔
    acceleration = f * fp - σ ^ 2 / 2 * fpp := by
  field_simp
  constructor <;> intro h <;> nlinarith

/-- Along an Euler--Lagrange trajectory, the observed squared speed
    determines the effective potential up to an additive constant. -/
theorem observed_potential (σ a b : ℝ) (hab : a ≤ b)
    {f z : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hz : ContDiff ℝ 2 z)
    (hEL : ∀ t ∈ Set.Icc a b,
      deriv (deriv z) t = f (z t) * deriv f (z t) -
        σ ^ 2 / 2 * deriv (deriv f) (z t)) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc a b,
      effectivePotential σ f (z t) = deriv z t ^ 2 + C := by
  let E : ℝ → ℝ := fun t => deriv z t ^ 2 - effectivePotential σ f (z t)
  have hE : ∀ t ∈ Set.Icc a b, HasDerivAt E 0 t := by
    intro t ht
    have h1 := (hz.differentiable_deriv_two t).hasDerivAt.pow 2
    have h2 := (hasDerivAt_effectivePotential σ
      ((hf.differentiable (by norm_num)) (z t))
      (hf.differentiable_deriv_two (z t))).comp t
        ((hz.differentiable (by norm_num)) t).hasDerivAt
    apply (h1.sub h2).congr_deriv
    rw [hEL t ht]
    ring
  refine ⟨-E a, ?_⟩
  intro t ht
  have hbound := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := E) (f' := fun _ => (0 : ℝ)) (C := 0)
    (fun s hs => (hE s hs).hasDerivWithinAt) (by intro s hs; simp)
    ⟨le_rfl, hab⟩ ht
  have heq : E t = E a := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hbound))
  dsimp only [E] at heq ⊢
  linarith

end OMA.S_mo_428237

end Riccati

section Family


open scoped ContDiff

namespace OMA.S_mo_428237

def alternativePrimitive (σ d x : ℝ) : ℝ := -σ ^ 2 * Real.log (positiveSeed d x)

theorem positiveSeed_pos (d x : ℝ) : 0 < positiveSeed d x :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

theorem positiveSeed_hasDerivAt (d x : ℝ) :
    HasDerivAt (positiveSeed d)
      (Real.exp (x - d) - Real.exp (-(x - d))) x := by
  have h1 := ((hasDerivAt_id x).sub_const d).exp
  have h2 := (((hasDerivAt_id x).sub_const d).neg).exp
  convert h1.add h2 using 1 <;> (try rfl)
    <;> (try simp only [positiveSeed, id_eq, Pi.neg_apply, Pi.add_apply]) <;> ring

theorem positiveSeed_deriv (d : ℝ) :
    deriv (positiveSeed d) = fun x => Real.exp (x - d) - Real.exp (-(x - d)) := by
  funext x
  exact (positiveSeed_hasDerivAt d x).deriv

theorem positiveSeed_deriv_hasDerivAt (d x : ℝ) :
    HasDerivAt (deriv (positiveSeed d)) (positiveSeed d x) x := by
  rw [positiveSeed_deriv]
  have h1 := ((hasDerivAt_id x).sub_const d).exp
  have h2 := (((hasDerivAt_id x).sub_const d).neg).exp
  convert h1.sub h2 using 1 <;> (try rfl)
    <;> (try simp only [positiveSeed, id_eq, Pi.neg_apply, Pi.sub_apply]) <;> ring

theorem positiveSeed_contDiff (d : ℝ) (n : ℕ∞ω) : ContDiff ℝ n (positiveSeed d) := by
  exact (contDiff_id.sub contDiff_const).exp.add
    ((contDiff_id.sub contDiff_const).neg.exp)

theorem alternativeDrift_contDiff (σ d : ℝ) : ContDiff ℝ 1 (alternativeDrift σ d) := by
  have hd : ContDiff ℝ 1 (deriv (positiveSeed d)) := (positiveSeed_contDiff d 2).deriv'
  exact (contDiff_const.mul hd).div (positiveSeed_contDiff d 1)
    (fun x => ne_of_gt (positiveSeed_pos d x))

theorem alternativeDrift_smooth (σ d : ℝ) : ContDiff ℝ ∞ (alternativeDrift σ d) := by
  have hd : ContDiff ℝ ∞ (deriv (positiveSeed d)) :=
    (positiveSeed_contDiff d (∞ + 1)).deriv'
  exact (contDiff_const.mul hd).div (positiveSeed_contDiff d ∞)
    (fun x => ne_of_gt (positiveSeed_pos d x))

theorem effectivePotential_alternativeDrift (σ d x : ℝ) :
    effectivePotential σ (alternativeDrift σ d) x = σ ^ 4 := by
  rw [alternativeDrift, effectivePotential_logarithmicDrift σ
    (positiveSeed_hasDerivAt d x).differentiableAt
    (positiveSeed_deriv_hasDerivAt d x).differentiableAt
    (ne_of_gt (positiveSeed_pos d x)),
    (positiveSeed_deriv_hasDerivAt d x).deriv]
  exact mul_div_cancel_right₀ _ (ne_of_gt (positiveSeed_pos d x))

theorem alternativePrimitive_hasDerivAt (σ d x : ℝ) :
    HasDerivAt (alternativePrimitive σ d) (alternativeDrift σ d x) x := by
  have h := ((positiveSeed_hasDerivAt d x).log
    (ne_of_gt (positiveSeed_pos d x))).const_mul (-σ ^ 2)
  have he : alternativeDrift σ d x =
      -σ ^ 2 * ((Real.exp (x - d) - Real.exp (-(x - d))) / positiveSeed d x) := by
    unfold alternativeDrift logarithmicDrift
    rw [(positiveSeed_hasDerivAt d x).deriv]
    ring
  rw [he]
  exact h

theorem alternativeDrift_eq_zero_iff (σ d x : ℝ) (hσ : σ ≠ 0) :
    alternativeDrift σ d x = 0 ↔ x = d := by
  simp only [alternativeDrift, logarithmicDrift, positiveSeed_deriv]
  rw [div_eq_zero_iff]
  have hn : positiveSeed d x ≠ 0 := ne_of_gt (positiveSeed_pos d x)
  simp only [hn, or_false, mul_eq_zero, neg_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
    hσ, false_or, sub_eq_zero, Real.exp_eq_exp]
  constructor <;> intro h <;> linarith

/-- Translation gives pairwise different smooth, nonconstant alternatives. -/
theorem alternativeDrift_injective (σ : ℝ) (hσ : σ ≠ 0) :
    Function.Injective (alternativeDrift σ) := by
  intro d e h
  have hd : alternativeDrift σ d d = 0 := (alternativeDrift_eq_zero_iff σ d d hσ).mpr rfl
  rw [h] at hd
  exact (alternativeDrift_eq_zero_iff σ e d hσ).mp hd

theorem alternativeDrift_not_constant (σ d : ℝ) (hσ : σ ≠ 0) :
    ¬ ∃ c : ℝ, alternativeDrift σ d = fun _ => c := by
  rintro ⟨c, hc⟩
  have hd := (alternativeDrift_eq_zero_iff σ d d hσ).mpr rfl
  have he := (alternativeDrift_eq_zero_iff σ d (d + 1) hσ)
  rw [hc] at hd he
  simp only at hd he
  have : d + 1 = d := he.mp hd
  linarith

end OMA.S_mo_428237

end Family

section Main


open scoped ContDiff

namespace OMA.S_mo_428237

theorem alternative_same_minimizers_zero (σ d a b x₀ x₁ : ℝ) (hσ : σ ≠ 0)
    (z : ℝ → ℝ) :
    IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) z ↔
      IsGlobalMinimizer σ a b x₀ x₁ (fun _ => 0) z := by
  apply isGlobalMinimizer_iff_of_potential_shift σ a b x₀ x₁ (σ ^ 4)
    hσ (alternativeDrift_contDiff σ d) contDiff_const
    (H := alternativePrimitive σ d)
  · intro x
    simpa only [sub_zero] using alternativePrimitive_hasDerivAt σ d x
  · intro x
    simpa only [effectivePotential, deriv_const, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero, zero_add] using effectivePotential_alternativeDrift σ d x

theorem alternative_same_minimizers (σ d e a b x₀ x₁ : ℝ) (hσ : σ ≠ 0)
    (z : ℝ → ℝ) :
    IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) z ↔
      IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ e) z :=
  (alternative_same_minimizers_zero σ d a b x₀ x₁ hσ z).trans
    (alternative_same_minimizers_zero σ e a b x₀ x₁ hσ z).symm

theorem alternative_line_isGlobalMinimizer (σ d a b x₀ x₁ : ℝ)
    (hσ : σ ≠ 0) (hab : a < b) :
    IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) (line a b x₀ x₁) :=
  (alternative_same_minimizers_zero σ d a b x₀ x₁ hσ _).mpr
    (line_isGlobalMinimizer hab σ 0 x₀ x₁)

theorem alternative_globalMinimizer_eq_line (σ d a b x₀ x₁ : ℝ)
    (hσ : σ ≠ 0) (hab : a < b) {z : ℝ → ℝ}
    (hz : IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) z) :
    Set.EqOn z (line a b x₀ x₁) (Set.Icc a b) :=
  globalMinimizer_eq_line hab hσ
    ((alternative_same_minimizers_zero σ d a b x₀ x₁ hσ z).mp hz)

/-- A real family of smooth nonconstant drifts is indistinguishable by the
    full set of fixed-endpoint global minimizing paths, with nonempty and
    unique-on-the-time-interval minimizing data for every positive duration. -/
theorem response (σ : ℝ) (hσ : σ ≠ 0) :
    Function.Injective (alternativeDrift σ) ∧
    (∀ d : ℝ, ContDiff ℝ ∞ (alternativeDrift σ d) ∧
      ¬ ∃ c : ℝ, alternativeDrift σ d = fun _ => c) ∧
    (∀ d e a b x₀ x₁ : ℝ, ∀ z : ℝ → ℝ,
      IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) z ↔
        IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ e) z) ∧
    (∀ d a b x₀ x₁ : ℝ, a < b →
      IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) (line a b x₀ x₁) ∧
      ∀ z : ℝ → ℝ, IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) z →
        Set.EqOn z (line a b x₀ x₁) (Set.Icc a b)) := by
  refine ⟨alternativeDrift_injective σ hσ, ?_, ?_, ?_⟩
  · intro d
    exact ⟨alternativeDrift_smooth σ d, alternativeDrift_not_constant σ d hσ⟩
  · intro d e a b x₀ x₁ z
    exact alternative_same_minimizers σ d e a b x₀ x₁ hσ z
  · intro d a b x₀ x₁ hab
    refine ⟨alternative_line_isGlobalMinimizer σ d a b x₀ x₁ hσ hab, ?_⟩
    intro z hz
    exact alternative_globalMinimizer_eq_line σ d a b x₀ x₁ hσ hab hz

end OMA.S_mo_428237

end Main

theorem OMA.solution : type_of% @OMA.S_mo_428237.main := by
  intro σ hσ
  exact OMA.S_mo_428237.response σ hσ
