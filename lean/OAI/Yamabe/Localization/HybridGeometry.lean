module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Riemannian.Metric
public import OAI.Yamabe.Monopole.AlmostKahlerDef

/-! A metric, pointwise almost-Kähler data and a scalar cutoff interpolate between ordinary and calibrated regions. Separate cutoff functions enter the equation and the energy estimates. -/

namespace OAI

/-!
# Hybrid geometry for localization

Raw geometry. `σ` switches between ordinary (`0`) and calibrated (`1`) equations.
Energy cutoff `chi` switches separately.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open Set Filter Topology

namespace Yamabe.Localization

open Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
venues Y F

section
variable (X)

/-- Input geometry. twisted almost-Kähler data are used only where `σ` is positive. -/
structure HybridGeometry where
  g : Riemannian X
  kahlerData : X → TwistedAlmostKahler E
  σ : X → ℝ

end

namespace HybridGeometry

def ordinary (g : Riemannian X) : HybridGeometry X :=
  ⟨g, default, fun _ => 0⟩

def pure (g : Riemannian X) (ak : X → TwistedAlmostKahler E) : HybridGeometry X :=
  ⟨g, ak, fun _ => 1⟩

/-- Master cutoff. -/
def smoothStep (s : ℝ) : ℝ :=
  Real.smoothTransition (5*s) ^ 2

/-- A constant controlling derivatives of cutoffs. -/
@[irreducible]
def cutoffBound : ℝ :=
  1 + 10 * |sSup ((fun s => ‖deriv Real.smoothTransition s‖) '' Icc (-5) 5)|

/-- Equation cutoff: switches between .2 and .4. -/
def equationCutoff (b : HybridGeometry X) (x : X) : ℝ :=
  smoothStep (b.σ x - 0.2)

/-- Energy cutoff: switches between .6 and .8. -/
def energyCutoff (b : HybridGeometry X) (x : X) : ℝ :=
  smoothStep (b.σ x - 0.6)

def pull (f : X → Y) (b : HybridGeometry Y) : HybridGeometry X where
  g := b.g.pull f
  kahlerData := fun x => (b.kahlerData (f x)).pull (diff f x)
  σ := b.σ ∘ f

/-- One geometry is a pullback of another at the indicated point;
unused data may differ. -/
structure MatchesUnderLinearMap (b : HybridGeometry X) (c : HybridGeometry Y) (x : X) (y : Y)
    (L : E →L[ℝ] F) : Prop where
  g : b.g x = (c.g y).pull L
  σ : b.σ x = c.σ y
  almostKahler : 0 < b.σ x → b.kahlerData x = (c.kahlerData y).pull L

def MatchesAt (b : HybridGeometry X) (c : HybridGeometry Y) (f : X → Y) (x : X) : Prop :=
  MatchesUnderLinearMap b c x (f x) (diff f x)

def Matches (b : HybridGeometry X) (c : HybridGeometry Y) (f : X → Y) : Prop :=
  ∀ x, MatchesAt b c f x

end HybridGeometry
end Yamabe.Localization

end

end OAI
