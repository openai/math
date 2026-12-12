module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.Projective
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDolbeault
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration

/-!
# An analytic generation criterion

The sections theorem in the form needed for GAGA and for representing
near-ample classes on surfaces. Also prescribing curvature by ∂∂̄.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira

open Analytic Analytic.Kahler Analytic.Form
open Filter TopologicalSpace
open scoped Topology

variable (X : Type) [TopologicalSpace X] [Plots X]

/-- Working model for holomorphic line bundles. We trivialize fibers
discontinuously. Then `frame f x` ought to mean f is a holomorphic frame
near x; taking only a cofinal collection of frames is sufficient too
(we don't require closure under multiplication by holomorphic units). -/
structure Frames where
  frame : (X → ℂ) → X → Prop
  cover (x : X) : ∃ f, frame f x
  ne_zero {f x} : frame f x → f x ≠ 0
  persist {f x} : frame f x → ∀ᶠ y in 𝓝 x, frame f y
  ratio {f g x} : frame f x → frame g x → HolAt (f / g) x

variable {X}

def Frames.IsSection (L : Frames X) (s : X → ℂ) : Prop :=
  ∀ x f, L.frame f x → HolAt (s / f) x

/-- The twist L ⊗ H^k is globally generated. -/
def GeneratedTwist (L H : Frames X) (k : ℤ) : Prop :=
  ∀ x, ∃ s : X → ℂ, s x ≠ 0 ∧
    ∀ y f g, L.frame f y → H.frame g y → HolAt (s / (f * (fun z ↦ g z ^ k))) y

/-- Can cut out each point set-theoretically by global sections. -/
def Frames.Isolates (H : Frames X) : Prop :=
  ∀ x : X, ∃ (ι : Type) (_ : Finite ι) (s : ι → X → ℂ), (∀ i, H.IsSection (s i)) ∧
    ∀ y, (∀ i, s i y = 0) ↔ y = x

variable [CManifold X]

/-- A closed real (1,1)-form. -/
structure Curvature (η : Form X) : Prop where
  closed : d η = 0
  type : η.HasType 1 1
  real : bar η = η

def ddbar {U : Opens X} (u : Form X U) : Form X U :=
  (Complex.I / (2 * Real.pi : ℂ)) • del (dbar u)

/-- The metric with raw weight exp(-φ) for norm squared has curvature η.
Normalization for c₁. The local potential in frame f is φ − log ‖f‖². -/
def Frames.Represents (L : Frames X) (φ : X → ℝ) (η : Form X) : Prop :=
  ∀ x f, L.frame f x →
    ∃ (U : Opens X) (u : Form X U), x ∈ U ∧ u.HasDeg 0 ∧
      (∀ y ∈ U, u.value y = ↑(φ y - Real.log (‖f y‖ ^ 2))) ∧
      ddbar u = restr le_top η

def Frames.HasMetric (L : Frames X) (η : Form X) : Prop :=
  ∃ φ, L.Represents φ η

def Above (η : Form X) (ω : KForm X) (C : ℝ) : Prop :=
  ∀ {n : ℕ} (e : Chart X (Cn n)) (z : Cn n), z ∈ e.target →
    Positive ((η - (C : ℂ) • ω.form).eval e.symm z)

/-- A quantitative threshold. Roughly: if ω is provided by a hyperplane
metric, line bundles with curvature above Cω are very ample (more precisely:
their -1 twist is generated).

Used to state results appropriate over families, where we'd like a single
threshold. -/
def GenerationBound (ω : KForm X) (C : ℝ) : Prop :=
  ∀ L H : Frames X, H.Isolates → H.HasMetric ω.form →
    ∀ η, Curvature η → L.HasMetric η → Above η ω C →
      GeneratedTwist L H (-1)

/-- Desired properties of the reference Fubini–Study form. -/
def FS {ι : Type} [Finite ι] (ω : KForm (CP ι)) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    (g : X → CP ι) (hg : HolImmersion g), Function.Injective g →
    ∀ (H : Frames X) (s : ι → X → ℂ), (∀ i, H.IsSection (s i)) →
    (∀ x, AlgebraicGeometry.PSpace.Rep (g x) (fun i ↦ s i x)) →
      H.Isolates ∧ H.HasMetric (ω.pull g hg).form

/-- Analytic input for GAGA and Lefschetz (1,1). -/
structure Results : Prop where
  reference (ι : Type) [Finite ι] : ∃ ω : KForm (CP ι), FS ω
  high {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [MetrizableSpace X]
      [CompactSpace X] (ω : KForm X) (L H : Frames X) :
    H.Isolates → H.HasMetric ω.form → ∀ᶠ k : ℕ in atTop, GeneratedTwist L H k
  metric {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [MetrizableSpace X]
      [CompactSpace X] (L : Frames X) :
    ∃ η, Curvature η ∧ L.HasMetric η
  prescribe {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [MetrizableSpace X]
      [CompactSpace X] (_ω : KForm X) (L : Frames X) (η η' : Form X) :
    Curvature η → L.HasMetric η → Curvature η' →
    integralClass 2 η = integralClass 2 η' → L.HasMetric η'

end OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
