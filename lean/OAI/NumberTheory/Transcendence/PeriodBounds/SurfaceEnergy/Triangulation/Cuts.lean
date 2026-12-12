module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface

/-!
# Triangulation of cut surfaces

*Arithmetic estimates* §C7 (6518). Statement. `CutSurfaces`.

For compact oriented surfaces, and pieces obtained by cutting.
Smooth up to boundaries and corners. We allow prescribing sides
on the cut piece.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

/-- Oriented smooth local coordinates on an ambient surface `S`, even allowing boundary.
One chart through each point. A chart need not have open image;
transition germs extend with positive Jacobian (smoothness tested at the point). -/
structure Coordinates (S : Type) [TopologicalSpace S] where
  src : S → Set S
  read : S → S → ℂ
  center (a) : a ∈ src a
  source (a) : IsOpen (src a)
  embedding (a) : IsEmbedding ((src a).domRestrict (read a))
  change {a b x} (ha : x ∈ src a) (hb : x ∈ src b) :
    ∃ f : ℂ → ℂ, read b =ᶠ[𝓝 x] f ∘ read a ∧
      ContDiffAt ℝ ∞ f (read a x) ∧ 0 < (fderiv ℝ f (read a x)).det

variable {S : Type} [TopologicalSpace S]

def Coordinates.view (c : Coordinates S) (a : S) (U : Set S) : Set ℂ :=
  c.read a '' (c.src a ∩ U)

/-- Regular cutting condition at a frontier point `x`.
The frontier lies along a finite family of outgoing smooth arcs.
Use one representative per arc germ, without duplicates. -/
structure Walls (c : Coordinates S) (U : Set S) (x : S) (R : Set (ℝ → ℂ)) : Prop where
  finite : R.Finite
  nonempty : R.Nonempty
  base {r} : r ∈ R → r 0 = c.read x x
  smooth {r} : r ∈ R → ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ r t
  regular {r} : r ∈ R → deriv r 0 ≠ 0
  cut {r} : r ∈ R → ∀ᶠ t in 𝓝[>] 0, r t ∉ c.view x U
  cover (ε : ℝ) : 0 < ε → ∀ᶠ y in 𝓝[frontier U] x, ∃ r ∈ R, c.read x y ∈ r '' Icc 0 ε
  /-- Positive sector angles. In particular one can take all outgoing tangent
  rays distinct. We even allow tangency as long as sectors in U still have
  positive angle. Test between tangent rays, by transverse line sections. -/
  angle {r s} (hr : r ∈ R) (hs : s ∈ R) (hne : r ≠ s)
    (tan : SameRay ℝ (deriv r 0) (deriv s 0))
    (L : ℂ →L[ℝ] ℝ) (transverse : ∀ r ∈ R, L (deriv r 0) ≠ 0) :
    ∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ 𝓝[>] (0:ℝ), L (r p.1) = L (s p.2) →
      r p.1 ≠ s p.2 ∧ ¬ openSegment ℝ (r p.1) (s p.2) ⊆ c.view x U

/-- A region in the surface; `U` always denotes the open part.
Can also take the whole surface (minus any boundary). -/
structure Cutting (c : Coordinates S) (U : Set S) : Prop where
  open_U : IsOpen U
  view (a) : IsOpen (c.view a U)
  compact : IsCompact (closure U)
  walls (x) : x ∈ frontier U → ∃ R, Walls c U x R

variable {T : Type} [TopologicalSpace T]

/-- Normal compactification: split the branches at the frontier, giving
the cut piece. Use with `S` Hausdorff. The boundary of the piece
is the complement of `π ⁻¹' U`. -/
structure Piece (U : Set S) (π : T → S) : Prop where
  hausdorff : T2Space T
  compact : CompactSpace T
  continuous : Continuous π
  dense : Dense (π ⁻¹' U)
  unique (x) : x ∈ U → ∃! t, π t = x
  finite (x) : (π ⁻¹' {x}).Finite
  normal (t) (N : Set T) : N ∈ 𝓝 t →
    ∃ A ∈ 𝓝[π ⁻¹' U] t, A ⊆ N ∩ (π ⁻¹' U) ∧ IsPreconnected A

variable {ι κ : Type}

local notation "I" => Icc (0:ℝ) 1

/-- Smooth triangulation regular up to the sides.
`border` identifies boundary. Face signs included. -/
structure SmoothTri (c : Coordinates S) (U : Set S) (π : T → S)
    (M : Mesh ι) (p : ι → ℂ → T) : Prop where
  presents : M.Presents p
  border (t) : π t ∉ U ↔ ∃ e ∈ M.rim, t ∈ (p e.1 ∘ M.side e) '' I
  smooth (i a z) : z ∈ patch → π (p i z) ∈ c.src a →
    ContDiffWithinAt ℝ ∞ (c.read a ∘ π ∘ p i) patch z ∧
      0 < M.sign i * (fderivWithin ℝ (c.read a ∘ π ∘ p i) patch z).det

/-- A particularly nice one. -/
structure FineTri (c : Coordinates S) (U : Set S) (π : T → S)
    (M : Mesh ι) (p : ι → ℂ → T) : Prop extends SmoothTri c U π M p where
  positive (i) : M.neg i = false
  chart (i) : ∃ a, MapsTo (π ∘ p i) patch (c.src a)
  inj (i) : InjOn (π ∘ p i) patch

/-- Prescribing regular parameterized sides on the boundary.
They needn't cover it. No collisions involving an interior side point.
-/
structure Sides (c : Coordinates S) (U : Set S) (π : T → S)
    (b : κ → ℝ → T) : Prop where
  boundary (i) : MapsTo (b i) I (π ⁻¹' U)ᶜ
  continuous (i) : ContinuousOn (b i) I
  smooth (i s) : s ∈ I →
    let f := c.read (π (b i s)) ∘ π ∘ b i
    ContDiffWithinAt ℝ ∞ f I s ∧ derivWithin f I s ≠ 0
  disjoint {i j s t} : s ∈ Ioo (0:ℝ) 1 → t ∈ I → b i s = b j t → i = j ∧ s = t

/-- Positive boundary orientation: any inward tangent points weakly
to the left. -/
def PositiveSide (c : Coordinates S) (U : Set S) (π : T → S) (b : ℝ → T) : Prop :=
  ∀ s ∈ Ioo (0:ℝ) 1,
    let g := c.read (π (b s)) ∘ π
    let v := deriv (g ∘ b) s
    ∀ (r : ℝ → T), r 0 = b s → Tendsto r (𝓝[>] 0) (𝓝[π ⁻¹' U] (b s)) →
      ∀ w, HasDerivWithinAt (g ∘ r) w (Ici 0) 0 →
        0 ≤ v.re * w.im - v.im * w.re

/-- Adjacent pair of cut-points on the unit interval. -/
structure Gap (D : Set ℝ) where
  lo : ℝ
  hi : ℝ
  left : lo ∈ D
  right : hi ∈ D
  lt : lo < hi
  adj : Disjoint (Ioo lo hi) D

/-- Affine parametrization. -/
def Gap.param {D : Set ℝ} (d : Gap D) (s : ℝ) : ℝ :=
  (1-s)*d.lo + s*d.hi

/-- Compatible: each piece of each given side corresponds to a rim edge
traversed affinely. Forward if the side is positive. -/
def Respects (c : Coordinates S) (U : Set S) (π : T → S)
    (M : Mesh ι) (p : ι → ℂ → T) (b : κ → ℝ → T) (D : Set ℝ) : Prop :=
  ∃ f : κ × Gap D → Edge ι, Function.Injective f ∧
    ∀ i d,
      let e := f (i,d)
      e ∈ M.rim ∧
        (EqOn (p e.1 ∘ M.side e) (b i ∘ d.param) I ∨
          ¬ PositiveSide c U π (b i) ∧
          EqOn (p e.1 ∘ M.side e) (fun s => b i (d.param (1-s))) I)

/-- A choice of finitely many marks, including both ends. -/
structure Marks (D : Set ℝ) : Prop where
  sub : D ⊆ I
  zero : 0 ∈ D
  one : 1 ∈ D
  finite : D.Finite

/-- Availability of a triangulation (plain, or compatible with given sides
and vertices). Given data, we can choose any sufficiently refined marks
along the sides. This lets us synchronize across many cut pieces. -/
structure Triangulable (c : Coordinates S) (U : Set S) (π : T → S) : Prop where
  plain : ∃ (ι : Type) (_ : Finite ι) (M : Mesh ι) (p : ι → ℂ → T), FineTri c U π M p
  marked {κ : Type} [Finite κ] (b : κ → ℝ → T) (A : Set T)
    (sides : Sides c U π b) (finite : A.Finite) :
    ∃ D₀ : Set ℝ, Marks D₀ ∧
      ∀ D, Marks D → D₀ ⊆ D →
        ∃ (ι : Type) (_ : Finite ι) (M : Mesh ι) (p : ι → ℂ → T),
          FineTri c U π M p ∧ Respects c U π M p b D ∧
            ∀ v ∈ A, ∃ i j, p i (corner j) = v

/-- Smooth triangulation theorem. -/
class CutSurfaces : Prop where
  split {S : Type} [TopologicalSpace S] [T2Space S] {c : Coordinates S} {U : Set S}
    (h : Cutting c U) :
    ∃ (T : Type) (_ : TopologicalSpace T) (π : T → S), Piece U π
  triangulate {S : Type} [TopologicalSpace S] [T2Space S] {c : Coordinates S} {U : Set S}
    (h : Cutting c U)
    {T : Type} [TopologicalSpace T] {π : T → S} (hπ : Piece U π) :
    Triangulable c U π

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
