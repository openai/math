module
public import OAI.Yamabe.Localization.InitialRigidityStatement
import OAI.Yamabe.Localization.InitialRigidityVanish
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.Bundle.SmoothConfigs
import OAI.Yamabe.Manifolds.Bundle.SectionNorm
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Monopole.EquationAlgebra
import OAI.Yamabe.Monopole.EquationRegular
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Manifolds.Bundle.GaugeDifferential
import OAI.Yamabe.Monopole.DeformationComplex
import OAI.Yamabe.Manifolds.Bundle.Isometries
import OAI.Yamabe.Manifolds.Density.MetricMeasure
public import OAI.Yamabe.TorusCap.Marking.NeighborhoodSeed
public import OAI.Yamabe.Localization.GeometricBounds
public import OAI.Yamabe.Localization.EquationConstructionDef
public import OAI.Yamabe.Localization.InitialCore
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Monopole.OrbitDistancesDef
import OAI.Yamabe.Localization.CanonicalLabel
import OAI.Yamabe.Localization.CanonicalCharge
import OAI.Yamabe.TorusCap.Marking.LabelBasic
import OAI.Yamabe.Localization.EquationConstruction
import OAI.Yamabe.Monopole.CalibrationExistence

namespace OAI

/-!
# Initial infinitesimal rigidity

Final assembly; here we interface with the family smoothness and
infinitesimal gauge action. At the end we export both the uniqueness
theorem and the infinitesimal one.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.InitialSolution.Exact

open MeasureTheory Set
open Manifolds Monopole
open scoped NormedInstances

venues X E

variable
  {q : Equation X} {B : Bundle X SpinGaugeGroup} {z dz : Configuration X}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
/-- Joint continuity of the norm of the residual's derivative along the line. -/
private theorem joint (hq : q.RegularBackground B.rotationBundle) (hB : B.Regular ⊤)
    (hz : B.SmoothConfig ⊤ z) (hdz : B.configDifferences.SmoothSection ⊤ dz) :
    Continuous (fun p : ℝ × X => ‖q.linearization B (z + p.1 • dz) dz p.2‖) := by
  have v : (B.configDifferences.pull (Prod.snd : ℝ × X → X)).SmoothSection ⊤ (dz ∘ Prod.snd) :=
    hdz.pull smooth_snd
  have line : B.ConfigFamily ⊤ (fun s : ℝ => z + s • dz) :=
    hz.configFamily.add (B := fun s : ℝ => s • dz) (v.smul smooth_fst)
  have fam := hq.regularFamily_aux (T := ℝ) hB.rotationBundle
  have reg : (B.equationTarget.pull Prod.snd).SmoothSection ⊤
      (fun p : ℝ × X => q.linearization B (z + p.1 • dz) dz p.2) :=
    fun ⟨s, x⟩ => fam.vw_linearizationWithin (dz := fun _ => dz) (z := fun s : ℝ => z + s • dz)
      (mem_univ x) uniqueDiffOnLeaves_univ (fun x _ => hB x) (line s x) (v (s, x))
  exact reg.continuous_norm (B.isometric_equationTarget.pull _)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
private theorem linear_add (hB : B.Regular ⊤) {u v : Configuration X}
    (hu : B.configDifferences.SmoothSection ⊤ u) (hv : B.configDifferences.SmoothSection ⊤ v) :
    q.linearization B z (u + v) = q.linearization B z u + q.linearization B z v :=
  funext fun x => Equation.linearizationWithin_add (mem_univ x) uniqueDiffOnLeaves_univ (hB x)
    ((hu x).of_le le_top) ((hv x).of_le le_top)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem rigid : Rigidity X := rigidity

variable [CompactSpace X] [Boundaryless X]
  {a : X → TwistedAlmostKahler E} {k : Calibration.Coefficients} {t H L : ℝ}

private theorem normal_case
    (cal : Calibrated a k t H L q B)
    (hz : B.SmoothConfig ⊤ z)
    (sol : q.operator B z = 0)
    (par : q.nabla B z.A z.v = 0)
    (reg : ∀ x, (a x).distRegularOrbit (q.solderForm x) (z.v x) = 0)
    (hdz : B.configDifferences.SmoothSection ⊤ dz)
    (lin : q.linearization B z dz = 0)
    (normal : ∀ x, NormalToGaugeOrbit (z.v x) (dz.v x)) :
    dz = 0 := by
  cases isEmpty_or_nonempty X
  · exact funext fun x => isEmptyElim x
  have hq := cal.equation
  have hB := cal.bundle
  have hm := hq.metric hB.rotationBundle
  have := hm.isLocallyFiniteMeasure
  have := hm.isOpenPosMeasure
  refine vanish cal sol par reg (fun s => hz.add (hdz.const_smul s)) lin normal
    (hdz.v.continuous_norm B.isometric_positiveSpinors) ?_ (joint hq hB hz hdz)
  exact fun s x => Equation.hasDerivAt_operatorWithin_line (mem_univ x) uniqueDiffOnLeaves_univ (hB x)
    ((hz x).of_le le_top) ((hdz x).of_le le_top)
    (hq.differentiable_prescription (fun x _ => hB.rotationBundle x) (mem_univ x)) s

public theorem linRigid : LinearRigidity X := by
  intro a k t H L q B z cal hz sol par reg dz hdz lin
  -- Normalizing gauge
  obtain ⟨ξ, hξ, normal⟩ := exists_normal hz.v hdz.v (fun x => regularSpinor (reg x))
  have gauge := hz.actionDerivative cal.bundle hξ
  have lin_zero := Equation.linearization_dact_eq_zero cal.equation cal.bundle hz hξ sol
  refine ⟨ξ, hξ, ?_⟩
  symm
  rw [← sub_eq_zero]
  have sub : B.configDifferences.SmoothSection ⊤ (dz - B.actionDerivative ξ z) := hdz.sub gauge
  refine normal_case cal hz sol par reg sub ?_ normal
  have e := linear_add (q := q) (z := z) cal.bundle sub gauge
  rw [sub_add_cancel, lin, lin_zero, add_zero] at e
  exact e.symm

end Yamabe.Localization.InitialSolution.Exact

end OAI

namespace OAI

/-!
# Initial local rigidity
-/

set_option autoImplicit false

public section

namespace Yamabe.Localization.InitialSolution
open Manifolds

venues X E

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
/-- Uniqueness of parallel regular configurations up to unique gauge. -/
theorem unique_gauge : Exact.Rigidity X :=
  Exact.rigid

/-- Smooth infinitesimal exactness of the globally calibrated solution. -/
theorem smooth_exact [CompactSpace X] [Boundaryless X] : Exact.LinearRigidity X :=
  Exact.linRigid

end Yamabe.Localization.InitialSolution

end
end OAI

namespace OAI

/-!
# Initial canonical solution
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Localization.InitialSolution.Canonical

open Manifolds Monopole TorusCap TorusCap.Marking Clutching MeasureTheory
open scoped Yamabe.NormedInstances

venue X E4

theorem exists_canonical_solution [CompactSpace X] [Boundaryless X] [ConnectedSpace X]
    {o : Orientation X} (_ho : o.Regular) {P : Bundle X SO4} (hP : P.Regular ⊤)
    {b : HybridGeometry X} (hb : b.Regular o)
    {A C : ℝ} (hA : 1 ≤ A) (_hC : A ≤ C)
    (hbound : b.Bound A C)
    (hs : ∀ x, b.σ x = 1)
    (hvol : (∫ _x, (1 : ℝ) ∂b.g.volumeMeasure) = 8 * Real.pi ^ 2)
    {q : Equation X} {t : ℝ} (hq : b.AssociatedEquation o P q A t)
    {j : DiskBundle → X} (hj : Smooth ⊤ j)
    {r : DiskBundle → SO4} (hr : (P.pull j).SmoothBundleMap 1 ⊤ r)
    {θ : Solder DiskBundle E4}
    (hθ : Solder.rotate r (Solder.pull j q.solderForm) = θ)
    (hbth : InitialCore o b j θ)
    {W : Bundle X SpinGaugeGroup → Configuration X → Prop}
    (hw : ∀ (B : Bundle X SpinGaugeGroup), B.Regular ⊤ → B.rotationBundle = P → charge o B.adjointGaugeBundle = target →
      ∀ z : Configuration X, B.SmoothConfig ⊤ z → q.operator B z = 0 →
      (W B z ↔ q.nabla B z.A z.v = 0 ∧ ∀ x, (b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x) = 0)) :
    OpeningSeed o P j r q W := by
  have hp (x : X) : 0 < b.σ x := (hs x).symm ▸ zero_lt_one
  have hp' (x : X) : 0.4 < b.σ x := by rw [hs]; norm_num

  -- Global hypotheses for the canonical solution.
  have h : AlmostKahlerEndpoint P q b.kahlerData :=
    { bundle := hP
      equation := hq.good
      valid := fun x => hq.valid hb (hp x)
      alpha := funext fun x => (hq.α_eq_almostKahler hb (hp' x)).eq_of_nhds
      prescription := fun x => ⟨_, _, _, Calibration.coefficients_good, hq.prescription_eq_almostKahler (hp' x)⟩ }

  rw [← hq.metric] at hvol
  have hc := h.charge hvol
  have hc' : charge o (B P).adjointGaugeBundle = target := by rw [← hq.orient]; exact hc
  have hreg := dReg_configuration q b.kahlerData

  -- Stronger hypotheses for uniqueness and infinitesimal exactness.
  have he : Exact.Calibrated b.kahlerData Calibration.coefficients t (HybridGeometry.weightFactor A) (HybridGeometry.maxWeight A) q (B P) :=
    { bundle := h.good
      equation := by rw [rot_B]; exact h.equation
      almostKahler := h.valid
      alpha := by rw [rot_B]; exact h.alpha
      good := Calibration.coefficients_good
      prescription := fun x => hq.prescription_eq_almostKahler (hp' x)
      low := fun x => ((hbound x).weight hA (hp x)).1
      high := fun x => ((hbound x).weight hA (hp x)).2
      short_bound := fun x => by rw [hq.metric]; exact ((hbound x).almostKahler (hp x)).p
      torsion_bound := fun x => by rw [hq.metric]; exact (hbound x).torsion hA (hp x)
      volume := by simpa using hvol
      target := hc }

  -- Core identities.
  obtain ⟨_, hcore⟩ := h.coreLaw hj hr (hθ.symm ▸ hbth)

  refine ⟨B P, mark r, configuration q b.kahlerData, gauge q b.kahlerData, {
    good := h.good
    rot := rot_B _
    charge := hc'
    isMark := isMark hr
    sol := ⟨h.smooth, h.op⟩
    marked := ⟨(hw _ h.good (rot_B _) hc' _ h.smooth h.op).mpr ⟨h.parallel, hreg⟩,
      Label.mark_active hcore.liftPair⟩
    regular := smooth_exact he h.smooth h.op h.parallel hreg
    gauge := h.isGauge
    deck := ⟨rfl, fun x => ⟨_, rfl⟩⟩
    wind := hcore.windPair
    unique := ?_ }⟩
  intro B' hb' hrot hc'' z hs' hz
  obtain ⟨hn, hd⟩ := (hw _ hb' hrot hc'' _ hs'.1 hs'.2).mp hz
  exact (unique_gauge b.kahlerData h.good hb' (by rw [rot_B, hrot]) he.equation
    h.smooth hs'.1 h.parallel hn hreg hd).exists

end Yamabe.Localization.InitialSolution.Canonical

end
end OAI

/-! The fully calibrated initial geometry admits a canonical solution with parallel spinor in the regular orbit. -/

namespace OAI

/-!
# Initial canonical solution
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Localization.InitialSolution

open Manifolds Monopole TorusCap TorusCap.Marking Clutching MeasureTheory
open scoped Yamabe.NormedInstances

venue X E4

theorem exists_canonical_solution [CompactSpace X] [Boundaryless X] [ConnectedSpace X]
    {o : Orientation X} (ho : o.Regular) {P : Bundle X SO4} (hP : P.Regular ⊤)
    {b : HybridGeometry X} (hb : b.Regular o)
    {A C : ℝ} (hA : 1 ≤ A) (hC : A ≤ C)
    (hbound : b.Bound A C)
    (hs : ∀ x, b.σ x = 1)
    (hvol : (∫ _x, (1 : ℝ) ∂b.g.volumeMeasure) = 8 * Real.pi ^ 2)
    {q : Equation X} {t : ℝ} (hq : b.AssociatedEquation o P q A t)
    {j : DiskBundle → X} (hj : Smooth ⊤ j)
    {r : DiskBundle → SO4} (hr : (P.pull j).SmoothBundleMap 1 ⊤ r)
    {θ : Solder DiskBundle E4}
    (hθ : Solder.rotate r (Solder.pull j q.solderForm) = θ)
    (hbth : InitialCore o b j θ)
    {W : Bundle X SpinGaugeGroup → Configuration X → Prop}
    (hw : ∀ (B : Bundle X SpinGaugeGroup), B.Regular ⊤ → B.rotationBundle = P → charge o B.adjointGaugeBundle = target →
      ∀ z : Configuration X, B.SmoothConfig ⊤ z → q.operator B z = 0 →
      (W B z ↔ q.nabla B z.A z.v = 0 ∧ ∀ x, (b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x) = 0)) :
    OpeningSeed o P j r q W :=
  Canonical.exists_canonical_solution ho hP hb hA hC hbound hs hvol hq hj hr hθ hbth hw

end Yamabe.Localization.InitialSolution

end

end OAI
