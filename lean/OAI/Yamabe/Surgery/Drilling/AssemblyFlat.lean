module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Localization.GeometricBounds
public import OAI.Yamabe.Localization.GeometricInequalities
import OAI.Yamabe.Localization.SignPull
import OAI.Yamabe.Localization.CutoffProperties
import OAI.Yamabe.Manifolds.Riemannian.Riemannian
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.ProductModel
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace OAI

/-!
# Drilling preserves the marker bounds

If we modify a fully calibrated geometry inside a disk, retaining
the metric on the residual calibrated region, the ramp-free energy
marker criteria transfer with loss in slack. The costs are a calibrated
volume loss in the reference metric, the dirty activation zone
(reference volume), and the squared negative part of scalar curvature
in the new metric.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Surgery.Drilling.Assembly

open Set Filter Topology
open Manifolds
open scoped Yamabe.NormedInstances
open _root_.OAI.Yamabe.Localization MeasureTheory

/-!
## Integral bookkeeping for drilling

The drilled and reference measures agree on an open set Ω that
contains everything off the modified disk D.

We control:
* calibrated mass after activation, losing at most the *reference*
  volume of D;
* dark marker: retain the old marker off D, charge a unit on the
  activated disk where still using calibration, and charge the scalar
  curvature cost on the rest of the disk.
-/

section

variable {X : Type} [MeasurableSpace X]
  {μ ν : Measure X} [IsFiniteMeasure μ]
  {Ω D : Set X}

/-- Calibrated mass for a cutoff supported inside Ω and full off D. -/
theorem mass_bookkeeping (hΩ : MeasurableSet Ω) (hD : MeasurableSet D)
    (heq : ν.restrict Ω = μ.restrict Ω) {χ : X → ℝ}
    (int : Integrable χ μ) (range : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (zero : ∀ x ∉ Ω, χ x = 0) (one : ∀ x ∉ D, χ x = 1) :
    μ.real univ - μ.real D ≤ ∫ x, χ x ∂ν ∧
      ∫ x, χ x ∂ν ≤ μ.real univ := by
  have e : ∫ x, χ x ∂ν = ∫ x, χ x ∂μ := by
    have h : Ω.indicator χ = χ := by
      ext x
      by_cases hx : x ∈ Ω
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, zero x hx]
    rw [← h, integral_indicator hΩ, integral_indicator hΩ, heq]
  have vol : (∫ _x, (1:ℝ) ∂μ) = μ.real univ := by simp
  rw [e, ← vol]
  constructor
  · have i : Integrable (D.indicator (1 : X → ℝ)) μ := (integrable_const 1).indicator hD
    rw [sub_le_iff_le_add, ← integral_indicator_one hD, ← integral_add int i]
    apply integral_mono (integrable_const 1) (int.add i)
    intro x
    change 1 ≤ χ x + D.indicator 1 x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      exact le_add_of_nonneg_left (range x).1
    · rw [indicator_of_notMem hx, add_zero, one x hx]
  · exact integral_mono int (integrable_const 1) (fun x => (range x).2)

/-- Construct a new marker controlled in integral. -/
theorem marker_bookkeeping (hΩ : MeasurableSet Ω) (hD : MeasurableSet D)
    (heq : ν.restrict Ω = μ.restrict Ω) (full : Dᶜ ⊆ Ω)
    {d cost : X → ℝ}
    (hd : Integrable d μ) (hd0 : ∀ x, 0 ≤ d x)
    (hc : Integrable cost ν) (hc0 : ∀ x, 0 ≤ cost x) :
    ∃ d', Integrable d' ν ∧ (∀ x, 0 ≤ d' x) ∧
      (∫ x, d' x ∂ν) ≤ (∫ x, d x ∂μ) + μ.real D + (∫ x in D, cost x ∂ν) ∧
      (∀ x ∉ D, d' x = d x) ∧
      (∀ x ∈ D, d' x < 1 → x ∉ Ω ∧ d' x = cost x) := by
  let a := d + D.indicator 1
  have h1 : Integrable (D.indicator (1 : X → ℝ)) μ := (integrable_const 1).indicator hD
  have ha : Integrable a μ := hd.add h1
  have ha0 (x) : 0 ≤ a x :=
    add_nonneg (hd0 x) (indicator_nonneg (fun _ _ => zero_le_one) x)
  have h1' : Integrable (Ω.indicator a) ν := by
    rw [integrable_indicator_iff hΩ, IntegrableOn, heq]
    exact ha.integrableOn
  have h2' := hc.indicator hD
  refine ⟨fun x => Ω.indicator a x + D.indicator cost x, h1'.add h2', ?_, ?_, ?_, ?_⟩
  · intro x
    exact add_nonneg
      (indicator_nonneg (fun x _ => ha0 x) x)
      (indicator_nonneg (fun x _ => hc0 x) x)
  · have le : (∫ x in Ω, a x ∂μ) ≤ (∫ x, d x ∂μ) + μ.real D := by
      rw [← integral_indicator_one hD, ← integral_add hd h1]
      exact setIntegral_le_integral ha (Filter.Eventually.of_forall ha0)
    rw [integral_add h1' h2', integral_indicator hΩ, heq, integral_indicator hD]
    exact add_le_add le le_rfl
  · intro x hx
    dsimp only
    rw [indicator_of_mem (full hx), indicator_of_notMem hx, add_zero]
    change d x + D.indicator 1 x = _
    rw [indicator_of_notMem hx, add_zero]
  · intro x hx
    dsimp only
    rw [indicator_of_mem hx]
    by_cases hw : x ∈ Ω
    · rw [indicator_of_mem hw]
      intro h
      exfalso
      apply not_le.mpr h
      refine le_add_of_le_of_nonneg ?_ (hc0 x)
      change 1 ≤ d x + D.indicator 1 x
      rw [indicator_of_mem hx]
      exact le_add_of_nonneg_left (hd0 x)
    · rw [indicator_of_notMem hw, zero_add]
      exact fun _ => ⟨hw, rfl⟩
end

/-!
## Transfer
-/

open Localization.Energy (volumeTarget)

venues X E
variable [CompactSpace X]

/-- Modify in D, retaining metric on the residual calibration. -/
public structure TransitionBounds (a b : HybridGeometry X) (D : Set X) (o : Orientation X) :
    Prop where
  old_regular : a.Regular o
  new_regular : b.Regular o
  range (x) : b.σ x ∈ Icc (0:ℝ) 1
  ref (x) : a.σ x = 1
  ak : b.kahlerData = a.kahlerData
  same (x) : 0 < b.σ x → b.g x = a.g x
  region : MeasurableSet D
  outside : ∀ x ∉ D, b.σ x = 1

namespace TransitionBounds

variable {a b : HybridGeometry X} {D : Set X} {o : Orientation X} (p : TransitionBounds a b D o) {ν C ε e : ℝ}
include p

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] in
private theorem open_pos : IsOpen {x | 0 < b.σ x} :=
  isOpen_lt continuous_const p.new_regular.σ.continuous

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] in
private theorem restrict :
    b.g.volumeMeasure.restrict {x | 0 < b.σ x} = a.g.volumeMeasure.restrict {x | 0 < b.σ x} := by
  exact Riemannian.volumeMeasure_restrict_congr p.open_pos.measurableSet (fun x => p.same x)

private theorem finite : IsFiniteMeasure a.g.volumeMeasure := by
  have := Riemannian.SmoothMetric.isLocallyFiniteMeasure p.old_regular.g
  infer_instance

private theorem int_cost :
    Integrable (fun x => (max 0 (-b.g.scalar x)) ^ 2) b.g.volumeMeasure := by
  have := Riemannian.SmoothMetric.isLocallyFiniteMeasure p.new_regular.g
  have c : Continuous b.g.scalar :=
    (Bundle.SmoothFiberMetric.smooth_scalar (g := b.g) ⊤ (by simpa using p.new_regular.g)).continuous
  exact ((continuous_const.max c.neg).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem hardy
    (ha : SignInequality a.g {x | 0 < a.σ x} (fun x => (a.kahlerData x).axis) C ε) :
    SignInequality b.g {x | 0 < b.σ x} (fun x => (b.kahlerData x).axis) C ε := by
  refine ha.pull (f := id) p.new_regular.g p.old_regular.g p.open_pos
    (fun _ _ => LocalDiffeomorphismAt.id) (injOn_id _) ?_ ?_ ?_
  · intro x _
    change 0 < a.σ x
    rw [p.ref]; exact zero_lt_one
  · intro x hx
    change Gram.pull (diff id x) (a.g x) = b.g x
    rw [diff_id, p.same x hx]
    exact Gram.pull_id _
  · intro x _
    rw [diff_id, p.ak]
    exact (image_id _).symm

private theorem mass
    (vol : a.g.volumeMeasure.real univ = volumeTarget)
    (loss : a.g.volumeMeasure.real D ≤ volumeTarget / 2) :
    (∫ x, b.energyCutoff x ∂b.g.volumeMeasure) ∈ Icc (volumeTarget / 2) volumeTarget := by
  have := p.finite
  have int : Integrable b.energyCutoff a.g.volumeMeasure := by
    exact p.new_regular.energyCutoff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have range (x) : b.energyCutoff x ∈ Icc (0:ℝ) 1 := by
    exact ⟨b.energyCutoff_nonneg x, b.energyCutoff_le_one x⟩
  have zero (x) (hx : x ∉ {x | 0 < b.σ x}) : b.energyCutoff x = 0 := by
    have h : b.σ x = 0 := le_antisymm (le_of_not_gt hx) (p.range x).1
    exact HybridGeometry.energyCutoff_zero (by rw [h]; norm_num)
  have one (x) (hx : x ∉ D) : b.energyCutoff x = 1 := by
    exact HybridGeometry.energyCutoff_one (by rw [p.outside x hx]; norm_num)
  obtain ⟨lo, hi⟩ := mass_bookkeeping p.open_pos.measurableSet
    p.region p.restrict int range zero one
  rw [vol] at lo hi
  exact ⟨le_trans (by linarith only [loss]) lo, hi⟩

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] [CompactSpace X] in
private theorem clear_outside (x : X) (hx : x ∉ D) {d r : ℝ}
    (ha : a.ControlledAt ν C x d r) : b.ControlledAt ν C x d r := by
  have h := p.outside x hx
  rcases ha with ⟨_, good⟩ | ⟨h0, _⟩
  · refine Or.inl ⟨h, ?_⟩
    rw [p.ak, p.same x (h.symm ▸ zero_lt_one)]
    exact good
  · exact False.elim (one_ne_zero ((p.ref x).symm.trans h0))

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] [CompactSpace X] in
private theorem clear_inside (hC : 1 ≤ C) (x : X) (hx : ¬ 0 < b.σ x) {r : ℝ} :
    b.ControlledAt ν C x ((max 0 (-b.g.scalar x)) ^ 2) r :=
  Or.inr ⟨le_antisymm (le_of_not_gt hx) (p.range x).1,
    le_mul_of_one_le_left (sq_nonneg _) hC⟩

public theorem flat
    (hC : 1 ≤ C) (he : 0 ≤ e) (hε : 0 < ε)
    (vol : a.g.volumeMeasure.real univ = volumeTarget)
    (loss : a.g.volumeMeasure.real D ≤ volumeTarget / 2)
    (costs : a.g.volumeMeasure.real D +
      (∫ x in D, (max 0 (-b.g.scalar x)) ^ 2 ∂b.g.volumeMeasure) ≤ e/2 * ε)
    (ha : a.VanishingTransitionMarker ν C ε (e/2)) :
    b.VanishingTransitionMarker ν C ε e := by
  obtain ⟨d, ha⟩ := ha
  have := p.finite
  have full : Dᶜ ⊆ {x | 0 < b.σ x} :=
    fun x hx => show 0 < b.σ x by rw [p.outside x hx]; exact zero_lt_one
  obtain ⟨d', int, nonneg, dark, same, small⟩ :=
    marker_bookkeeping p.open_pos.measurableSet p.region p.restrict full
      ha.d_integrable ha.d_nonneg p.int_cost (fun _ => sq_nonneg _)
  have mass := p.mass vol loss
  refine ⟨d', {
    inside x _ := ha.inside x (by rw [p.ref]; exact zero_lt_one)
    d_nonneg := nonneg
    d_integrable := int
    r_mem := ha.r_mem
    r_measurable := ha.r_measurable
    clear := ?_
    mass_lo := mass.1
    mass_hi := mass.2.trans (le_add_of_nonneg_right (mul_nonneg he hε.le))
    errorBound := ?_
    transitionEstimate := TransitionSobolev.zero (div_nonneg he hε.le)
    signInequality := p.hardy ha.signInequality }⟩
  · intro x hx
    by_cases hin : x ∈ D
    · obtain ⟨hout, hd⟩ := small x hin hx
      rw [hd]
      exact p.clear_inside hC x hout
    · rw [same x hin] at hx ⊢
      exact p.clear_outside x hin (ha.clear x hx)
  · apply dark.trans
    rw [add_assoc]
    exact le_trans (add_le_add ha.errorBound costs) (le_of_eq (by ring))

end TransitionBounds

end Yamabe.Surgery.Drilling.Assembly

end

end OAI
