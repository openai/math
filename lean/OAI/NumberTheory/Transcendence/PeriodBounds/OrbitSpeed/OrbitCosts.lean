module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.OrientedCost

/-!
# Orbit costs

We use a picked coordinate chart at each point. In particular tangents to the identity
are represented by vectors in its model vector space. No bracket is needed. The
exponential is understood by the constant left-velocity ODE near zero on each line.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology ComplexConjugate

/-- Data on a vector space: a symmetric velocity form and a primitive form. -/
structure Dial (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : E →L[ℝ] E →L[ℝ] ℝ
  b : E →L[ℝ] E →L[ℝ] ℝ
  symm : ∀ v w, p v w = p w v
  nonneg : ∀ v, 0 ≤ p v v
  alt : ∀ v, b v v = 0
  positive : ∀ v w, 0 ≤ (p v v + p w w) / 2 + b v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [MetricSpace X]

def Dial.bill (D : Dial E) (v w : E) : ℝ :=
  (D.p v v + D.p w w) / 2 + D.b v w

/-- Read a density on `f` at `z` using tangent map `L`. In the last formula
the coframe is the oriented coordinate-to-orthonormal-coordinate transformation. -/
structure Dial.At (D : Dial E) (B : Form X) (f : ℂ → X) (z : ℂ)
    (L : ℂ →L[ℝ] E) : Prop where
  primitive : B.beta f z = D.b (L 1) (L Complex.I)
  cost : B.cost f z = D.bill (L 1) (L Complex.I)
  frame : ∀ g : ℂ → Op, 0 < (g z).det →
    let v := L ((g z).inverse 1)
    let w := L ((g z).inverse Complex.I)
    B.beta f z = D.b v w * (g z).det ∧
      dirichlet g f z + B.beta f z = D.bill v w * (g z).det

/-! ## Lie group formulation -/

structure Chart (G : Type*) [Group G] [TopologicalSpace G] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  coord : G → OpenPartialHomeomorph G E
  here : ∀ a, a ∈ (coord a).source
  mul (n : ℕ) (a b : G) :
    ContDiffAt ℝ n
      (fun z : E × E ↦ coord (a * b) ((coord a).symm z.1 * (coord b).symm z.2))
      (coord a a, coord b b)
  inv (n : ℕ) (a : G) :
    ContDiffAt ℝ n (fun z ↦ coord (a⁻¹) (((coord a).symm z)⁻¹)) (coord a a)

namespace Chart

variable {G : Type*} [Group G] [TopologicalSpace G]
  (C : Chart G E)

def left (g : ℂ → G) (z : ℂ) : ℂ →L[ℝ] E :=
  fderiv ℝ (fun w ↦ C.coord 1 ((g z)⁻¹ * g w)) z

/-- Smooth on the open set, tested in the picked charts. -/
def Regular (g : ℂ → G) (s : Set ℂ) : Prop :=
  ∀ z ∈ s, ContinuousAt g z ∧ ∀ n : ℕ, ContDiffAt ℝ n (fun w ↦ C.coord (g z) (g w)) z

/-- Exponential at 0 along lines, defined by the constant left-velocity ODE.
Only the germ on each line is constrained. -/
def Exponential (e : E → G) : Prop :=
  e 0 = 1 ∧ ∀ v, ∀ᶠ t in 𝓝 (0 : ℝ),
    ContinuousAt (fun s : ℝ ↦ e (s • v)) t ∧
    HasDerivAt (fun s : ℝ ↦ C.coord 1 ((e (t • v))⁻¹ * e (s • v))) v t

structure Formula (B : Form X) (x : X) (f : G → X) (D : Dial E) : Prop where
  speed (e : E → G) (he : C.Exponential e) (v : E) :
    Tendsto (fun h : ℝ ↦ dist x (f (e (h • v))) ^ 2 / h ^ 2)
      (𝓝[≠] 0) (𝓝 (D.p v v))
  density {s : Set ℂ} (hs : IsOpen s) (g : ℂ → G) (hg : C.Regular g s) :
    LocallyLipschitzOn s (f ∘ g) ∧
      ∀ᵐ z ∂volume.restrict s, D.At B (f ∘ g) z (C.left g z)

end Chart

/-- *Arithmetic estimates* Proposition C.27. -/
structure OrbitCost.{u,v,w} : Prop where
  exponential {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : Chart G E) : ∃ e, C.Exponential e
  differential {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : Chart G E)
    {g : ℂ → G} {s : Set ℂ} (hg : C.Regular g s) {z : ℂ} (hz : z ∈ s) :
    HasFDerivAt (fun w ↦ C.coord 1 ((g z)⁻¹ * g w)) (C.left g z) z
  orbit {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : Chart G E)
    {X : Type w} [MetricSpace X] [CompleteSpace X] [WSpace X] [Space X] [DiskSpace X]
    [PureSpace X]
    (B : Form X) (hB : B.Valid)
    (r : G →* (X ≃ᵢ X)) (hr : ∀ a, B.MapsTo B (r a))
    (x : X) (hx : ∃ K, ∃ s ∈ 𝓝 (C.coord 1 1),
      LipschitzOnWith K (fun z ↦ r ((C.coord 1).symm z) x) s) :
    ∃ D, C.Formula B x (fun a ↦ r a x) D

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
