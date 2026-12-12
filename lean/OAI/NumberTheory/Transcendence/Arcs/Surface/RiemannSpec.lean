module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.Analytic.Order

/-!
# Riemann surfaces and the comparator for thm:arcs (P4): bridge statement

`RiemannBridge` specifies the correspondence between the path-integral
presentation `Surface.Raw` of translation surfaces, as used in the main
comparator, and the ordinary analytic objects: compact connected Riemann
surfaces with nonzero holomorphic differential, marked at least at the
zeros. This is a separate corroboration (each object in either
presentation is realized in the other, with exactly matching periods,
area, multiplicities and isomorphisms).
-/

@[expose] public section
noncomputable section

open Topology Filter Set MeasureTheory

namespace OAI.NumberTheory.Transcendence.Arcs.Surface

open scoped Manifold

/-- Riemann surface structure with nonzero holomorphic differential.
Mathlib complex 1-manifold; differential via holomorphic coefficients
in charts. Like the charts themselves, coefficients are represented by
total functions relevant only on their domains (and here also only for
atlas members). No `Raw` assumptions. Compactness etc. external. -/
structure Riemann (X : Type) [TopologicalSpace X] where
  atlas : ChartedSpace ℂ X
  manifold : letI := atlas; IsManifold 𝓘(ℂ) 1 X
  coeff : OpenPartialHomeomorph X ℂ → ℂ → ℂ
  hol ⦃e⦄ : e ∈ atlas.atlas → AnalyticOnNhd ℂ (coeff e) e.target
  compat ⦃e d⦄ : e ∈ atlas.atlas → d ∈ atlas.atlas → ∀ x ∈ e.source ∩ d.source,
    coeff e (e x) = coeff d (d x) * deriv (d ∘ e.symm) (e x)
  nonzero : ∃ e ∈ atlas.atlas, ∃ z ∈ e.target, coeff e z ≠ 0

namespace Riemann

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (η : Riemann X)

def charts : Set (OpenPartialHomeomorph X ℂ) := η.atlas.atlas

def Marked (marks : Set X) : Prop :=
  ∀ e ∈ η.charts, ∀ x ∈ e.source, η.coeff e (e x) = 0 → x ∈ marks

def Orders (k : X → ℕ) : Prop :=
  ∀ e ∈ η.charts, ∀ x ∈ e.source,
    analyticOrderAt (η.coeff e) (e x) + 1 = ↑(k x)

/-- The cocycle is integration of the differential. Usual definition by
local primitives, giving integrals on all paths, no path regularity needed.
Every point has a neighborhood on which integration along any path equals
difference of endpoint values of a primitive with derivative exactly the
differential. -/
def Integrates (c : Cocycle X ℂ) : Prop :=
  ∀ e ∈ η.charts, ∀ x ∈ e.source, ∃ U ∈ 𝓝 x, U ⊆ e.source ∧
    ∃ f, Primitive c U f ∧ ∀ y ∈ U, HasDerivAt (f ∘ e.symm) (η.coeff e (e y)) (e y)

/-- Flat area: in a chart with differential `a(z) dz`, measure
`|a(z)|² dx dy`. -/
def HasArea [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ e ∈ η.charts, ∀ s ⊆ e.source, MeasurableSet s →
    μ s = ∫⁻ z in e '' s, ENNReal.ofReal (‖η.coeff e z‖ ^ 2)

/-- Map of Riemann surfaces preserving differentials, for given continuous `φ`. -/
def Maps (ν : Riemann Y) (φ : X → Y) : Prop :=
  ∀ e ∈ η.charts, ∀ d ∈ ν.charts, ∀ x ∈ e.source, φ x ∈ d.source →
    AnalyticAt ℂ (d ∘ φ ∘ e.symm) (e x) ∧
    η.coeff e (e x) = ν.coeff d (d (φ x)) * deriv (d ∘ φ ∘ e.symm) (e x)

end Riemann

/-- Bridge between Riemann surfaces and `Raw`. -/
structure RiemannBridge : Prop where
  /-- Every marked object has a profile as in thm:arcs.
  With also finite nonempty marks, take `Profile` with the given data,
  Borel measurable sets, and these orders. -/
  profile {X : Type} [TopologicalSpace X]
      [CompactSpace X] [ConnectedSpace X] [T2Space X]
      (η : Riemann X) (marks : Set X) :
    η.Marked marks →
      PathConnectedSpace X ∧ LocallyPathConnectedSpace X ∧ SecondCountableTopology X ∧
      ∃ k, (∀ x, 0 < k x) ∧ (∀ x, x ∉ marks → k x = 1) ∧ η.Orders k

  /-- In any profile, the periods cocycle of the differential gives a `Raw`. -/
  represent {B : Profile} (η : Riemann B.X) : η.Orders B.k →
    η.Marked B.marks ∧ ∃! α : Raw B, η.Integrates α.c

  /-- Conversely, every `Raw` of the profile arises this way. -/
  all {B : Profile} (α : Raw B) :
    ∃ η, Riemann.Orders η B.k ∧ η.Integrates α.c

  /-- Exact area match. -/
  area {B : Profile} (η : Riemann B.X) (α : Raw B)
      (h : η.Integrates α.c) (μ : Measure B.X) :
    η.HasArea μ ↔ μ = α.vol

  /-- Exact match of isomorphisms (marks/labels/level data preservation
  additional on both sides as desired). RHS of equivalence is
  `Remark.Sends` when the profile is fixed and φ a re-marking.
  Also, branch orders automatically preserved.

  In particular a Raw determines the Riemann data uniquely up to
  presentation (biholomorphic by identity with same differential). -/
  iso {B C : Profile} (η : Riemann B.X) (ν : Riemann C.X)
      (α : Raw B) (β : Raw C)
      (ho : η.Orders B.k) (ho' : ν.Orders C.k)
      (h : η.Integrates α.c) (h' : ν.Integrates β.c)
      (φ : B.X ≃ₜ C.X) :
    ((η.Maps ν φ ∧ ν.Maps η φ.symm) ↔
      ∀ ⦃x y⦄ (p : Curves.πpath x y),
        β.c.ev (p.map ⟨φ, φ.continuous⟩) = α.c.ev p) ∧
    (η.Maps ν φ → ∀ x, C.k (φ x) = B.k x)

end OAI.NumberTheory.Transcendence.Arcs.Surface
