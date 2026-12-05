module

public import OAI.Yamabe.Localization.HybridGeometry
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.ThreeTorus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.Yamabe.Localization.SpinRateDef
public import OAI.Yamabe.TorusCap.Hexagonal.Frame
public import OAI.Yamabe.Manifolds.Tube.Identification
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric

namespace OAI

/-!
A family of parallel tori connects a calibrated region to the surgery seam. Its distortion and
volume bounds control the variation of holonomy along this family.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Localization.Holonomy
open Yamabe.Manifolds Yamabe.TorusCap
open scoped Yamabe.NormedInstances

structure TorusAnnulus (X : Type) where
  /-- Terminal radius. -/
  innerRadius : ℝ
  /-- Outermost radius. -/
  outerRadius : ℝ
  parametrization : ℝ × Tor3 → X
  coframe : Solder (ℝ × Tor3) E4

namespace TorusAnnulus

variable {X : Type}

def domain (c : TorusAnnulus X) := Set.Icc c.innerRadius c.outerRadius ×ˢ (Set.univ : Set Tor3)

def outerBand (c : TorusAnnulus X) :=
    Set.Ioo (c.outerRadius / 2) c.outerRadius ×ˢ (Set.univ : Set Tor3)

def angular (i : Fin 3) : ℝ × (Fin 3 → ℝ) := (0,Pi.single i 1)

/-- Coordinate basis, radial direction first. -/
def basis : (Fin 4 → ℝ) ≃L[ℝ] (ℝ × (Fin 3 → ℝ)) :=
  (Fin.consEquivL ℝ (fun _ : Fin 4 => ℝ)).symm

def det (L : (ℝ × (Fin 3 → ℝ)) →L[ℝ] E4) : ℝ :=
  (E4.equiv.toContinuousLinearMap ∘L L ∘L basis.toContinuousLinearMap).toLinearMap.det

def jacobian (c : TorusAnnulus X) (x : ℝ × Tor3) := |det (c.coframe x)|

/-- The unit exterior cut is the terminal slice. -/
structure Matches (c : TorusAnnulus X) (t : Tube X Tor3) : Prop where
  ann : ∀ y : Tor3, c.parametrization (c.innerRadius,y) = t.centralSlice y
  solder : ∀ (y : Tor3) (v : Fin 3 → ℝ), c.coframe (c.innerRadius,y) (0,v) = Hexagonal.frameL (0,v)

variable [TopologicalSpace X] [Space X] [Model X E4]

structure Valid (c : TorusAnnulus X) (o : Orientation X) (b : HybridGeometry X) (R : ℝ) : Prop where
  innerRadius_pos : 0 < c.innerRadius
  innerRadius_le : c.innerRadius ≤ c.outerRadius / 2
  log_le : Real.log c.outerRadius - Real.log c.innerRadius ≤ Real.exp (0.01 * R)
  so : SmoothOn ⊤ c.parametrization c.domain
  inj : Set.InjOn c.parametrization c.domain
  solder : Solder.RegularOn 1 ⊤ c.coframe c.domain
  metric : Set.EqOn (Riemannian.pullWithin c.parametrization c.domain b.g) c.coframe.metric c.domain
  pos : Orientation.PreservesOrientationOn c.coframe.orient o c.parametrization c.domain

  /-- Distortion estimate for a radial strip swept by a short loop. -/
  distortion : ∀ x ∈ c.domain, ∀ i : Fin 3, i ≠ 0 →
    x.1 * ‖c.coframe x (1,0)‖ ^ 2 * ‖c.coframe x (angular i)‖ ^ 2 ≤
      Real.exp (0.79 * R) * c.jacobian x
  /-- Where not standard, small total volume (thus small total curvature). -/
  thin : ∀ x ∈ c.domain, 0 < b.σ (c.parametrization x) →
    x.1 * c.jacobian x ≤ Real.exp (-0.86 * R)

  calibratedBand : ∀ x ∈ c.outerBand, b.σ (c.parametrization x) = 1
  thick : ∀ x ∈ c.outerBand, Real.exp (-0.90 * R) ≤ x.1 * c.jacobian x
  speed : ∀ x ∈ c.outerBand, ∀ i : Fin 3, i ≠ 0 → ‖c.coframe x (angular i)‖ ≤ 1
  tiny : ∀ x ∈ c.outerBand, ∀ i : Fin 3, i ≠ 0 →
    SmallSpinRateAt (Yamabe.Monopole.TwistedAlmostKahler.mpull c.parametrization b.kahlerData) c.coframe x (angular i) (Real.exp (-0.01 * R))

end TorusAnnulus

/-- TorusAnnulus existence, terminating on the given tube seam in standard frame. -/
def ExteriorHolonomy {X : Type} [TopologicalSpace X] [Space X] [Model X E4]
    (o : Orientation X) (b : HybridGeometry X) (R : ℝ) (t : Tube X Tor3) : Prop :=
  ∃ c : TorusAnnulus X, c.Valid o b R ∧ c.Matches t

end Yamabe.Localization.Holonomy

end

end

end OAI
