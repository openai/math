module

public import OAI.Yamabe.Manifolds.Bundle.Connection
public import OAI.Yamabe.Manifolds.Orientation.TopForms
public import OAI.Yamabe.Monopole.GaugeGroupLie
public import OAI.Yamabe.Clutching.ChargeLattice
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OAI

/-!
# Chern–Weil forms and charge

We use the projected bundle with structure group `AdjointGaugeGroup`. Curvature
is an adjoint-valued 2-form. The Euclidean inner product of the
node projections is invariant; pairing curvature with itself gives
a characteristic 4-form. On oriented closed 4-manifolds its integral,
divided by `-8π²`, is the charge component.

`chernSimonsWithin` is the relative Chern–Simons transgression, with all formulas
usable on subdomains.
-/

@[expose] public section
noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Clutching
open Manifolds Monopole
open scoped Yamabe.NormedInstances RealInnerProductSpace

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inner product on node projections. -/
def chargePairing (i : Node) : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] ℝ :=
  (show GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] ℝ from innerSL ℝ).bilinearComp (GaugeAlgebra.node i) (GaugeAlgebra.node i)

theorem cwPair_apply (i) (x y) :
    chargePairing i x y = ⟪GaugeAlgebra.node i x, GaugeAlgebra.node i y⟫ :=
  rfl

/-- Connection difference, as an adjoint-valued 1-form. -/
def connectionDifference (A₀ A₁ : Connection X AdjointGaugeGroup) : Form X GaugeAlgebra 1 :=
  fun x => Alternating.of1 (A₁ x - A₀ x)

/-- The quadratic term in curvature: `connectionSquare a x (u,v) = [a x u, a x v]`. -/
def connectionSquare (a : Form X GaugeAlgebra 1) : Form X GaugeAlgebra 2 :=
  fun x => (2⁻¹ : ℝ) • Alternating.wedge (Lie.ad AdjointGaugeGroup) (a x) (a x)

/-- Node characteristic form. -/
def chernWeilWithin (B : Bundle X AdjointGaugeGroup) (A : Connection X AdjointGaugeGroup)
    (s : Set X) (i : Node) :
    Form X ℝ 4 :=
  fun x =>
    (2 : ℝ) • Alternating.wedge (chargePairing i) (B.curvatureWithin A s x) (B.curvatureWithin A s x)

/-- Relative Chern–Simons form transgressing `chernWeilWithin`. -/
def chernSimonsWithin (B : Bundle X AdjointGaugeGroup) (A₀ A₁ : Connection X AdjointGaugeGroup)
    (s : Set X) (i : Node) :
    Form X ℝ 3 :=
  fun x =>
    let a := connectionDifference A₀ A₁
    (2 : ℝ) • Alternating.wedge (chargePairing i) (a x)
      (B.curvatureWithin A₀ s x + B.curvatureWithin A₁ s x - (3⁻¹ : ℝ) • connectionSquare a x)

/-- Codimension-two primitive for the triangle formula. -/
def cornerTransgression (A₀ A₁ A₂ : Connection X AdjointGaugeGroup) (i : Node) : Form X ℝ 2 :=
  fun x =>
    (2 : ℝ) • Alternating.wedge (chargePairing i) (connectionDifference A₀ A₁ x) (connectionDifference A₁ A₂ x)

abbrev chernWeil (B : Bundle X AdjointGaugeGroup) (A : Connection X AdjointGaugeGroup) :
    Node → Form X ℝ 4 :=
  chernWeilWithin B A Set.univ

abbrev chernSimons (B : Bundle X AdjointGaugeGroup) (A₀ A₁ : Connection X AdjointGaugeGroup) :
    Node → Form X ℝ 3 :=
  chernSimonsWithin B A₀ A₁ Set.univ

variable [MeasurableSpace X] [FiniteDimensional ℝ E]

/-- Charge vector of a gauge-adjoint bundle. Intended on oriented closed
4-manifolds. -/
def charge (o : Orientation X) (B : Bundle X AdjointGaugeGroup) (i : Node) : ℝ :=
  o.integralForm Set.univ (chernWeil B B.defaultConn i) / (-8 * Real.pi^2)

end Yamabe.Clutching

end

end

end OAI
