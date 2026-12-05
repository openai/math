module

public import OAI.Yamabe.Localization.EnergyDensity
public import OAI.Yamabe.Localization.GeometricBounds
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
import OAI.Yamabe.Localization.EnergyDecouple
import OAI.Yamabe.Localization.EnergyWeighted
import OAI.Yamabe.Localization.CutoffProperties
import OAI.Yamabe.Monopole.OrbitDistances
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Riemannian.Convergence

namespace OAI

/-!
# Guard proofs

For continuity, it suffices to test along smooth parameter families
with global zeroth-order spinor regularity, using independent parameters
for the equation and spinor and then restricting to a diagonal.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Energy.OrbitDistance
open Manifolds Monopole
open MeasureTheory Set Filter Topology
open scoped Yamabe.NormedInstances

venues X E
variable {o : Orientation X} {B : Bundle X SpinGaugeGroup}

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem regularOrbitIntegral_act (b : HybridGeometry X) (q : Equation X)
    (B' : Bundle X SpinGaugeGroup)
    {g : X → SpinGaugeGroup} (hg : ∀ x, SpinGaugeGroup.rot (g x) = 1) (z : Configuration X) :
    regularOrbitIntegral b q (B.act B' g z) = regularOrbitIntegral b q z := by
  have eq : regularOrbitDensity b q (B.act B' g z) = regularOrbitDensity b q z := by
    funext x
    change
      b.energyCutoff x * ((b.kahlerData x).distRegularOrbit (q.solderForm x) (SpinGaugeGroup.pos (g x) (z.v x))) ^ 2 =
      b.energyCutoff x * ((b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x)) ^ 2
    rw [TwistedAlmostKahler.distRegularOrbit_vertical _ _ (hg x)]
  rw [regularOrbitIntegral, regularOrbitIntegral, eq]

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem regularOrbitIntegral_eq_zero {b : HybridGeometry X} {q : Equation X}
    {z : Configuration X}
    (h : ∀ x, (b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x) = 0) : regularOrbitIntegral b q z = 0 := by
  simp [regularOrbitIntegral, regularOrbitDensity, h]

section

venues Y F

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [MeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y]
    [FiniteDimensional ℝ F] [RegularModel Y ⊤] in
public theorem regularOrbitDensity_matches
    {a : HybridGeometry X} {q : Equation X} {z : Configuration X} {x : X}
    {b : HybridGeometry Y} {q' : Equation Y} {z' : Configuration Y} {y : Y}
    {L : E →L[ℝ] F}
    (hb : b.Regular q'.solderForm.orient)
    (hmetric : q'.metric = b.g)
    (hi : (q'.solderForm y).IsInvertible)
    (hL : L.IsInvertible)
    (hm : a.MatchesUnderLinearMap b x y L)
    (g : SpinGaugeGroup)
    (hθ : q.solderForm x = SO4.mat (SpinGaugeGroup.rot g) ∘L ((q'.solderForm y) ∘L L))
    (hv : z.v x = SpinGaugeGroup.pos g (z'.v y)) :
    regularOrbitDensity a q z x = regularOrbitDensity b q' z' y := by
  have hc : a.energyCutoff x = b.energyCutoff y := by
    rw [HybridGeometry.energyCutoff, HybridGeometry.energyCutoff, hm.σ]
  rw [regularOrbitDensity, regularOrbitDensity, hc]
  by_cases h : 0 < b.σ y
  · have hvld := hb.almostKahler h
    rw [← hmetric] at hvld
    have hreg := hvld.regular hi
    have hx : 0 < a.σ x := by rw [hm.σ]; exact h
    rw [hm.almostKahler hx, hθ, hv, ← ContinuousLinearMap.comp_assoc,
      TwistedAlmostKahler.distRegularOrbit_pull _ _ _ hL, hreg.distRegularOrbit_rotate]
  · rw [HybridGeometry.energyCutoff_zero ((not_lt.mp h).trans (by norm_num)), zero_mul, zero_mul]

end

variable [CompactSpace X]
variable {Y T : Type} [TopologicalSpace Y] [Space Y] [TopologicalSpace T] [Space T]

public theorem continuousAt_regularOrbitIntegral {b : Y → HybridGeometry X} {q : Y → Equation X}
    (hb : HybridGeometry.RegularFamily o b) (hq : Equation.RegularFamily B.rotationBundle q)
    (ho : ∀ y, (q y).solderForm.orient = o) (hg : ∀ y, (q y).metric = (b y).g)
    (hB : B.Regular ⊤)
    {f : T → Y} {z : T → Configuration X} {i : T}
    (hf : Continuous f)
    (hz : ∀ x, (B.positiveSpinors.pull Prod.snd).SmoothSectionAt 0 (fun p => (z p.1).v p.2) (i, x)) :
    ContinuousAt (fun t => regularOrbitIntegral (b (f t)) (q (f t)) (z t)) i := by
  apply decouple (fun y t => regularOrbitIntegral (b y) (q y) (z t))
    (hB.positiveSpinors.of_le le_top) hf hz
  intro R _ _ y t hy hv
  have hb' := hb.reparam hy
  have hd :
      Continuous (fun p : R × X =>
        regularOrbitDensity (b (y p.1)) (q (y p.1)) (z (t p.1)) p.2) :=
    weighted_fam (z := z ∘ t) hb' (hq.comp hy hB.rotationBundle)
      (fun _ => ho _) (fun _ => hg _) hB hv
      (fun a => a.1 * a.2.1 ^ 2) (by fun_prop) (by simp)
  refine (Riemannian.continuous_integral (g := fun r => (b (y r)).g)
    (f := fun r => regularOrbitDensity (b (y r)) (q (y r)) (z (t r))) hb'.g hd).congr ?_
  intro r
  rw [regularOrbitIntegral, hg]

public theorem continuousAt_regularOrbitIntegral_fixed {b : HybridGeometry X} {q : Equation X}
    (hb : b.Regular o) (hq : q.RegularBackground B.rotationBundle)
    (ho : q.solderForm.orient = o) (hg : q.metric = b.g)
    (hB : B.Regular ⊤)
    {z : T → Configuration X} {i : T}
    (hz : ∀ x, (B.positiveSpinors.pull Prod.snd).SmoothSectionAt 0 (fun p => (z p.1).v p.2) (i, x)) :
    ContinuousAt (fun t => regularOrbitIntegral b q (z t)) i :=
  continuousAt_regularOrbitIntegral (z := z) hb.const (hq.regularFamily_aux hB.rotationBundle) (fun _ => ho)
    (fun _ => hg) hB continuous_id hz

end Yamabe.Localization.Energy.OrbitDistance

end OAI

namespace OAI

/-!
# Properties of the integral guard

Families only need continuous spinor dependence (`SmoothSectionAt 0`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Energy
open Manifolds Monopole
open MeasureTheory Set Filter Topology
open scoped Yamabe.NormedInstances

venues X E
variable {o : Orientation X} {B : Bundle X SpinGaugeGroup}

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem regularOrbitIntegral_act (b : HybridGeometry X) (q : Equation X)
    (B' : Bundle X SpinGaugeGroup)
    {g : X → SpinGaugeGroup} (hg : ∀ x, SpinGaugeGroup.rot (g x) = 1) (z : Configuration X) :
    regularOrbitIntegral b q (B.act B' g z) = regularOrbitIntegral b q z :=
  OrbitDistance.regularOrbitIntegral_act (B := B) b q B' hg z

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem regularOrbitIntegral_eq_zero {b : HybridGeometry X} {q : Equation X}
    {z : Configuration X}
    (h : ∀ x, (b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x) = 0) : regularOrbitIntegral b q z = 0 :=
  OrbitDistance.regularOrbitIntegral_eq_zero (b := b) (q := q) (z := z) h

section

venues Y F

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ F]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] in
public theorem regularOrbitDensity_matches
    {a : HybridGeometry X} {q : Equation X} {z : Configuration X} {x : X}
    {b : HybridGeometry Y} {q' : Equation Y} {z' : Configuration Y} {y : Y}
    {L : E →L[ℝ] F}
    (hb : b.Regular q'.solderForm.orient)
    (hmetric : q'.metric = b.g)
    (hi : (q'.solderForm y).IsInvertible)
    (hL : L.IsInvertible)
    (hm : a.MatchesUnderLinearMap b x y L)
    (g : SpinGaugeGroup)
    (hθ : q.solderForm x = SO4.mat (SpinGaugeGroup.rot g) ∘L ((q'.solderForm y) ∘L L))
    (hv : z.v x = SpinGaugeGroup.pos g (z'.v y)) :
    regularOrbitDensity a q z x = regularOrbitDensity b q' z' y :=
  OrbitDistance.regularOrbitDensity_matches
    (q := q) (q' := q') (z := z) (z' := z') hb hmetric hi hL hm g hθ hv

end

variable [CompactSpace X]
variable {Y T : Type} [TopologicalSpace Y] [Space Y] [TopologicalSpace T] [Space T]

public theorem continuousAt_regularOrbitIntegral {b : Y → HybridGeometry X} {q : Y → Equation X}
    (hb : HybridGeometry.RegularFamily o b) (hq : Equation.RegularFamily B.rotationBundle q)
    (ho : ∀ y, (q y).solderForm.orient = o) (hg : ∀ y, (q y).metric = (b y).g)
    (hB : B.Regular ⊤)
    {f : T → Y} {z : T → Configuration X} {i : T}
    (hf : Continuous f)
    (hz : ∀ x, (B.positiveSpinors.pull Prod.snd).SmoothSectionAt 0 (fun p => (z p.1).v p.2) (i, x)) :
    ContinuousAt (fun t => regularOrbitIntegral (b (f t)) (q (f t)) (z t)) i :=
  OrbitDistance.continuousAt_regularOrbitIntegral (B := B) (z := z) hb hq ho hg hB hf hz

public theorem continuousAt_regularOrbitIntegral_fixed {b : HybridGeometry X} {q : Equation X}
    (hb : b.Regular o) (hq : q.RegularBackground B.rotationBundle)
    (ho : q.solderForm.orient = o) (hg : q.metric = b.g)
    (hB : B.Regular ⊤)
    {z : T → Configuration X} {i : T}
    (hz : ∀ x, (B.positiveSpinors.pull Prod.snd).SmoothSectionAt 0 (fun p => (z p.1).v p.2) (i, x)) :
    ContinuousAt (fun t => regularOrbitIntegral b q (z t)) i :=
  OrbitDistance.continuousAt_regularOrbitIntegral_fixed (B := B) (z := z) hb hq ho hg hB hz

end Yamabe.Localization.Energy

end OAI
