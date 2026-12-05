module

public import OAI.Yamabe.Localization.SignOrbitDef
import OAI.Yamabe.Localization.SignMatter
import OAI.Yamabe.Localization.SignIntegrals
import OAI.Yamabe.Localization.SignBranches
import OAI.Yamabe.Monopole.NormalTubeProjection
import OAI.Yamabe.Monopole.OrbitDistances
import OAI.Yamabe.Monopole.AlmostKahlerTorsion
import OAI.Yamabe.Monopole.CovariantDerivative
import OAI.Yamabe.Monopole.KineticEnergy
import OAI.Yamabe.Localization.DensityRegularity
import OAI.Yamabe.Localization.EquationConstruction
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Gram.Basic

namespace OAI

/-!
# Orbit bounds from sign and ramp tests

Realizing the abstract scene on an energy piece.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Localization.Sign

open Manifolds Monopole Energy
open Set Filter MeasureTheory
open scoped Topology Yamabe.NormedInstances

venues X E
variable [CompactSpace X]
variable {A C H ρ L : ℝ} {p : Profiles Spinor}
variable {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
    {t ν ε e : ℝ} {d r : X → ℝ} {x : X}

def cost (C : ℝ) := (HybridGeometry.cutoffBound * C)^2

/-- The canonical frame from the axis (purely pointwise). -/
def canon (b : HybridGeometry X) (q : Equation X) (x : X) : SpinGaugeGroup :=
    (b.kahlerData x).lift (q.solderForm x)

/-- Objects in a combined frame. -/
def coframe (q : Equation X) (s : X → SpinGaugeGroup) : Solder X E4 :=
  fun x => TwistedAlmostKahler.inFrame (q.solderForm x) (SpinGaugeGroup.rot (s x))

def om (q : Equation X) (s : X → SpinGaugeGroup) : Form X ℝ 2 :=
  fun x => TwistedAlmostKahler.omega (coframe q s x)

def field (z : Configuration X) (s : X → SpinGaugeGroup) (x : X) : Spinor :=
  SpinGaugeGroup.pos (s x)⁻¹ (z.v x)

def scene (b : HybridGeometry X) (q : Equation X) (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (p : Profiles Spinor) : TestFields X Spinor where
  g := q.metric
  U := {x | 0 < b.σ x}
  axis x := (b.kahlerData x).axis
  lift := om q (canon b q)
  rep := field z (canon b q)
  p := p
  chi := b.energyCutoff
  reg x := (b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x)
  dist x := (b.kahlerData x).distCalibratedOrbits (q.solderForm x) (z.v x)
  kineticDensity := q.kineticDensity B z

local notation "S" => scene b q B z p

variable {s : X → SpinGaugeGroup} {α : Form X ℝ 1}
variable (h : EstimateHypotheses b o q B z A C t) (hp : OrbitProfiles p H (cost C) ρ L)
    (hH : ∀ x, ‖z.v x‖ ≤ H)

omit [CompactSpace X] [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma chi_mem (b : HybridGeometry X) (x : X) : b.energyCutoff x ∈ Icc (0:ℝ) 1 :=
  ⟨b.energyCutoff_nonneg x, b.energyCutoff_le_one x⟩

include hH in
omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] in
lemma field_bound (s : X → SpinGaugeGroup) (x : X) : ‖field z s x‖ ≤ H := by
  rw [field, SpinGaugeGroup.norm_pos]
  exact hH x

include hp hH in
omit [CompactSpace X] [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma bounds_canon (x : X) : (S).Bounds (cost C) ρ L x ((S).rep x) :=
  hp.estimates (field_bound hH (canon b q) x) (chi_mem b x) (q.kineticDensity_nonneg B z x)

section

include h

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] in
lemma invertible (x : X) : (q.solderForm x).IsInvertible :=
  (h.associatedEquation.good.solder x trivial).2.self_of_nhdsWithin (mem_insert ..)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] in
lemma field_smooth (hs : B.SmoothFrameAt ⊤ s x) : SmoothAt 1 (field z s) x := by
  have hw := (h.config x).v.coord (hs.push SpinGaugeGroup.pos)
  have he : field z s = fun y => (SpinGaugeGroup.pos (s y)).symm (z.v y) := by
    funext y
    rw [field, map_inv]
    rfl
  rw [he]
  exact hw.of_le le_top

omit [CompactSpace X] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma support (hx : x ∈ tsupport b.energyCutoff) : 0.4 < b.σ x := by
  have hclosed : IsClosed {y | 0.6 ≤ b.σ y} :=
    isClosed_le continuous_const h.base.σ.continuous
  have hs : Function.support b.energyCutoff ⊆ {y | 0.6 ≤ b.σ y} :=
    fun y hy => le_of_not_gt (fun he => hy (HybridGeometry.energyCutoff_zero he.le))
  exact (show (0.4:ℝ) < 0.6 by norm_num).trans_le (closure_minimal hs hclosed hx)

local notation "P" => TwistedAlmostKahler.Presents q.solderForm.orient q.metric b.kahlerData (coframe q s) α x

include hp hH in
omit [CompactSpace X] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma bounds_frame (hf : P) : (S).Bounds (cost C) ρ L x (field z s x) := by
  have ha : TwistedAlmostKahler.Adapted (b.kahlerData x) (q.solderForm x) (SpinGaugeGroup.rot (s x)) := hf.adapted rfl
  have hr : TwistedAlmostKahler.Regular (b.kahlerData x) (q.solderForm x) := hf.valid.regular (invertible h x)
  change Estimates p (field z s x) (b.energyCutoff x)
    ((b.kahlerData x).distRegularOrbit _ _) ((b.kahlerData x).distCalibratedOrbits _ _) _ _ _ _
  rw [hr.distRegularOrbit_eq ha, hr.distCalibratedOrbits_eq ha]
  exact hp.estimates (field_bound hH s x) (chi_mem b x) (q.kineticDensity_nonneg B z x)

include hp

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] in
lemma compat (hf : P) : (S).CompatibleFrames x (om q s x) (field z s x) := by
  have haxis : (b.kahlerData x).axis = {om q s x, -om q s x} := by
    rw [hf.now.data, TwistedAlmostKahler.ofPresentation, TwistedAlmostKahler.axis_ofFrame]
    rfl
  have hne : om q s x ≠ -om q s x :=
    ne_neg_of_ne_zero (TwistedAlmostKahler.omega_ne_zero _ hf.inv)
  have hr : TwistedAlmostKahler.Regular (b.kahlerData x) (q.solderForm x) := hf.valid.regular (invertible h x)
  have ha : TwistedAlmostKahler.Adapted (b.kahlerData x) (q.solderForm x) (SpinGaugeGroup.rot (s x)) := hf.adapted rfl
  have hc : TwistedAlmostKahler.Adapted (b.kahlerData x) (q.solderForm x) (SpinGaugeGroup.rot (canon b q x)) := by
    rw [canon, TwistedAlmostKahler.lift, SpinGaugeGroup.rot_split]
    apply Classical.epsilon_spec
    exact ⟨_,ha⟩
  have he : (S).rep x = SpinGaugeGroup.pos ((canon b q x)⁻¹ * s x) (field z s x) := by
    change _ = (SpinGaugeGroup.pos ((canon b q x)⁻¹ * s x) * SpinGaugeGroup.pos (s x)⁻¹) (z.v x)
    rw [← map_mul, mul_inv_cancel_right]
    rfl
  obtain ⟨c, k, ⟨hom, -, hact⟩ | ⟨hom, -, hact⟩⟩ := hr.transition ha hc
  · rw [hact] at he
    obtain ⟨h1,h2⟩ := hp.invariant c k (field z s x)
    rw [← he] at h1 h2
    exact ⟨haxis, hne, h2, .inl ⟨hom,h1⟩⟩
  · rw [hact] at he
    obtain ⟨h1,h2⟩ := hp.flip c k (field z s x)
    rw [← he] at h1 h2
    exact ⟨haxis, hne, h2, .inr ⟨hom,h1⟩⟩

include hH

omit [CompactSpace X] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma frame (hs : B.SmoothFrameAt ⊤ s x) (hf : P) (hx : 0.4 < b.σ x) :
    (S).Frame (cost C) ρ L x (om q s) (field z s) where
  lift := hf.va_omega
  field := field_smooth h hs
  compat := hf.eventually.mono fun _ => compat h hp
  bounds := bounds_frame h hp hH hf
  corrected v := by
    refine ⟨SpinGaugeGroup.pos (s x)⁻¹ (q.nabla B z.A z.v x v), ?_, ?_⟩
    · rw [SpinGaugeGroup.norm_pos]
      exact Equation.sq_norm_nabla_le (invertible h x) v
    · exact hp.deriv_corrected (Defect.nabla_frame h.bundle h.associatedEquation.good
        (h.associatedEquation.α_eq_almostKahler h.base hx).self_of_nhds ((h.config x).v.of_le le_top) hs hf v)

end

include h in
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] in
lemma metric_nonneg (x : X) (v : E) : 0 ≤ b.g x v v :=
  ((h.base x).g.2.self_of_nhdsWithin (mem_insert ..)).nonneg v

include h hp hH in
lemma good (hL : 1 ≤ L) : (S).CutoffBounds (cost C) ρ L where
  one_le := hL
  label_smooth := hp.label_smooth
  orbitCutoff_smooth := hp.orbitCutoff_smooth
  metric x v := by
    change 0 ≤ q.metric x v v
    rw [h.associatedEquation.metric]
    exact metric_nonneg h x v
  chi := h.base.energyCutoff.of_le le_top
  chi_mem := chi_mem b
  chi_support := fun _ hx => lt_trans (by norm_num) (support h hx)
  slope x v := by
    change _ ≤ _ * q.metric x v v
    rw [h.associatedEquation.metric]
    exact ((h.bound x).energyCutoffDerivative (h.base x) v).trans
      (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (metric_nonneg h x v))
        (b.energyCutoff_le_one x))
  kineticDensity := h.regular.kineticDensity
  kineticDensity_nonneg := q.kineticDensity_nonneg B z
  guard := h.regular.regularOrbitDensity
  loss := h.regular.orbitDistanceDensity
  bounds := bounds_canon hp hH
  frame x hx := by
    have hx' := support h hx
    obtain ⟨f, α, hf⟩ := h.associatedEquation.valid h.base (lt_trans (by norm_num) hx')
    obtain ⟨s, hs, he⟩ := hf.comb_frame (h.bundle x) (h.associatedEquation.good.solder x trivial)
    exact ⟨_, _, frame h hp hH hs (hf.congr' .rfl .rfl .rfl he .rfl) hx'⟩

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace
    X] [Unparameterized X] [RegularModel X ⊤] in
lemma cutoffError (m : b.CutoffControl ν C d r) (x : X) : τ (b.energyCutoff x) ≤ d x := by
  rcases lt_or_ge (d x) 1 with hx | hx
  · refine le_trans ?_ (m.d_nonneg x)
    rcases m.clear x hx with ⟨he,-⟩ | ⟨he,-⟩
    · rw [HybridGeometry.energyCutoff_one (by rw [he]; norm_num)]
      simp [τ]
    · rw [HybridGeometry.energyCutoff_zero (by rw [he]; norm_num)]
      simp [τ]
  · exact (τ_le (chi_mem b x)).trans ((b.energyCutoff_le_one x).trans hx)

include h in
lemma budget (m : b.CutoffEstimates ν C ε e d r) :
    (S).LocalBounds C ρ ε e (actionDensity b q B z) d r where
  action x := by
    refine (mul_le_of_le_one_left (q.kineticDensity_nonneg B z x) (b.energyCutoff_le_one x)).trans ?_
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (b.energyCutoff_le_one x))
      (add_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)))
  cutoffError := cutoffError m.toCutoffControl
  r_mem := m.r_mem
  r_measurable := m.r_measurable
  integrable := h.regular.integrable
  iK := h.regular.integrable h.regular.actionDensity
  integratedCutoffError := by
    change Integrable _ q.metric.volumeMeasure
    rw [h.associatedEquation.metric]
    exact m.d_integrable
  iR := h.regular.transition ρ m.r_measurable m.r_mem
  hardy := by
    change SignInequality q.metric _ _ _ _
    rw [h.associatedEquation.metric]
    exact m.signInequality
  sobolev := by
    change TransitionSobolev q.metric _ _
    rw [h.associatedEquation.metric]
    exact m.transitionEstimate

include hp in
lemma orbitBounds (A : ℝ) (hL : 1 ≤ L) : OrbitBounds A C H ρ (finalBound C L) := by
  intro X E _ _ _ _ _ _ _ _ _ _ _ _ _ _ b o q B z t ν ε e d r h m hH hε he
  rw [← h.associatedEquation.metric]
  exact (TestFields.costs (good h hp hH hL) (budget h m)).combine hL hε he

public theorem orbit (_hA : 1 ≤ A) (_hC : A ≤ C) (H : ℝ) (hρ : 0 < ρ) :
    ∃ L ≥ (1:ℝ), OrbitBounds A C H ρ L := by
  obtain ⟨p, L, hL, hp⟩ := OrbitProfiles.of_tube CalibratedOrbit.exists_smooth_infDist_sq H (cost C) hρ
  exact ⟨_, finalBound_ge C hL, orbitBounds hp A hL⟩

end Yamabe.Localization.Sign

end
end OAI

namespace OAI

/-!
# Uniform orbit estimates
-/

set_option autoImplicit false

namespace Yamabe.Localization

open Manifolds Set Filter MeasureTheory
open scoped Topology Yamabe.NormedInstances

namespace Energy

public theorem exists_orbit_bounds
    {A C : ℝ} (hA : 1 ≤ A) (hC : A ≤ C) (H : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ L ≥ (1:ℝ), OrbitBounds A C H ρ L :=
  Sign.orbit hA hC H hρ

end Energy

end Yamabe.Localization

end OAI
