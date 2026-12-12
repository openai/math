module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodLift.Sheets
public import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.GeometricSystem
public import OAI.NumberTheory.Transcendence.GeometricPeriods.GermGeometry.Development


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodLift

open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems GermGeometry Filter _root_.Topology Groups Matrix
open scoped KaehlerDifferential

variable {W J : Hall} {n : Type} [DecidableEq n] [Fintype n]

namespace Track

variable (D : Track W)

/-- The coordinate f is selected. -/
def Selects (f : W.A) : Prop := ∃ j, D.g (D.idx j) = f

/-- Sheet geometry and elevation. -/
structure Delta : Prop where
  /-- Analytic parametrization with regular left inverse. -/
  chart (t u) (h : u ∈ (D.fine t).disk) :
    Glass (D.point t) u ∧ D.read (D.point t u) = u
  /-- f is submersive on the sheet (actually a chart coordinate). -/
  shoots {f} (h : D.Selects f) (t b) (hb : b ∈ D.S t) :
    ∃ g : Plot W, g.pt 0 = b ∧ (∀ᶠ z in 𝓝 (0 : ℂ), g.pt z ∈ D.S t) ∧
      g.hit (KaehlerDifferential.D ℚ W.A f) ≠ 0
  close {U} (h : U ∈ 𝓝 W.zero) : ∀ᶠ t in atTop, D.S t ⊆ U
  follows {J : Hall} (w : Widen J W) :
    ∃ (q : ℕ → Pair J D.σ) (C : ℕ), D.Follows w q ∧
      ∀ᶠ t in atTop, (q t).degree ≤ C * (D.pair t).degree

/-- Geometry of H and invariance under elevation. -/
structure HarborGroup (X : Folio W n) : Prop where
  closed (t) : ZClosed (D.H X t : Set (GL n ℂ))
  irr (t) : ZIrreducible (D.H X t : Set (GL n ℂ))
  rat (t) : DefinedOver ℚ (D.H X t : Set (GL n ℂ))
  fiber (t z) : (X.fiber ((D.pass t).lift z)).mt ≤ D.H X t
  le (t) : D.H X t ≤ X.mt
  generic (t z) (h : Generic z) :
    (X.fiber ((D.pass t).lift z)).mt = D.H X t
  above (t) {J : Hall} {w : Widen J W} {q : Pair J D.σ}
      (h : q.LiftOf w (D.pair t)) :
    along X (w.toPass.comp q.pass) = D.H X t

/-- Comparison at all signatures over the component. -/
def Compared (X : Folio W n) (P : W.Mark → GL n ℂ) : Prop :=
  ∀ᶠ t in atTop, ∀ z, P ((D.pass t).lift z) ∈ D.H X t

/-- Comparison (12.2) and subgroup containment (13.1). -/
structure Buoyant (X : Folio W n) (P : W.Mark → GL n ℂ)
    (ω : Matrix n n Ω[W.A⁄ℚ]) : Prop where
  day : Day P ω X.mt W.zero
  compared : D.Compared X P
  on_sheet :
    ∀ᶠ t in atTop, ∀ b ∈ D.S t,
      P b ∈ D.H X t ∧
      Full ω X.mt b ∧
      Contains P b (D.H X t) ∧
      ∀ f, D.Selects f → Flash P ω b f (D.H X t)

end Track

/-- The two sheets, starting at any nonconstant f.
See also ReturnBounds (specific coordinates, scale choices etc.). -/
structure Basin : Prop where
  starts {W : Hall} (x : Generic W.zero) {f : W.A}
      (h : Nonconstant f) : ∃ D : Track W, D.Selects f
  delta {W : Hall} (D : Track W) : D.Delta
  group {W : Hall} (D : Track W)
    {n : Type} [DecidableEq n] [Fintype n] {X : Folio W n}
    (v : X.GeometricSystem) : D.HarborGroup X

end OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodLift
