module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Interpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SphereDegree
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Hole and disk interpolation laws for W books

*Arithmetic estimates* (§C.4). For any nonempty complete CAT W disk target with the
order structure in PeriodRelations, we have the comparisons (also calls),
functoriality and disk recognition by comparison to hole maps.
For general W disk properties used with this statement
(e.g., pullback, locality, distance subharmonicity), see also
`DiskReturn.WeakMaps`. Statements about fees are separate as they require
more structure.
-/

@[expose] public section
noncomputable section

/-!
## Disk recognition

We use axial hole configurations on the sphere, leaving the
closed unit disk exposed; thus only these tests are needed to
recognize the disk interpolation. A separate approximation conclusion
is useful for constructing invariant subspaces.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric

universe u
variable {X : Type u} [MetricSpace X] [WSpace X]

local notation "D" => closedBall (0 : ℂ) 1

/-- A sphere of holes suitable for testing. -/
structure Hoop {ι : Type} (P : ι → Port (OnePoint ℂ)) : Prop where
  legal : Legal P
  loaded : Loaded P
  clear : MapsTo OnePoint.some D (ocean P)

/-- Comparison of an individual disk with interpolations of
holed spheres, just on the open unit disk in its ordinary coordinate.
This comparison plus continuity suffices for uniqueness. -/
def Tests (v : ℂ → X) : Prop :=
  ∀ {ι : Type} [Finite ι] [Nonempty ι] {P : ι → Port (OnePoint ℂ)}, Hoop P →
    ∀ {a : ι → X} {g : OnePoint ℂ → X}, Filled P a g →
      OAI.Analysis.Harmonic.Subharmonic (fun z => dist (v z) (g z)) (ball 0 1)

class ScoreVariables : Prop where
  test {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
      [DiskSpace X]
      (b : C(Circle, X)) {v : ℂ → X} (hc : ContinuousOn v D)
      (hb : ∀ z : Circle, v z = b z) :
      Tests v ↔ EqOn v (CAT.fill b) D
  approx {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
      [DiskSpace X] (b : C(Circle, X)) {ε : ℝ} (hε : 0 < ε) :
      ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι)
        (P : ι → Port (OnePoint ℂ)) (t : ι → Circle) (g : OnePoint ℂ → X),
        Hoop P ∧ Filled P (b ∘ t) g ∧
        ∀ z ∈ D, dist (CAT.fill b z) (g z) ≤ ε

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost

/-! ## ShiftedLattice comparison -/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT ShiftedLattice Set Metric Filter Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
variable {I : Type}

/-- Backing. -/
lemma loaded_of_connected [ConnectedSpace S] [Nonempty I] (P : I → Port S) : Loaded P :=
  fun x => ⟨Classical.arbitrary I,
    isPreconnected_univ.subset_connectedComponent (mem_univ x) (mem_univ _)⟩

/-- Backing for `Tests`. -/
lemma hoop_surface :
    IsSurface (OnePoint ℂ) ∧ CompactSpace (OnePoint ℂ) ∧ ConnectedSpace (OnePoint ℂ) ∧
    Hol (OnePoint.some : ℂ → _) :=
  ⟨inferInstance, inferInstance, inferInstance, Sail.hol_coe⟩

/-- ShiftedLattice comparison. -/
structure ImageLaw (X : Type*) [MetricSpace X] [WSpace X]
    [Lattice X] [Book X] : Prop where
  volume : WMap (vol : X → ℝ)
  sh_call {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {f g : S → X} {r : S → ℝ} {s : Set S}
    (hf : WeakHarmonic f s) (hg : WeakHarmonic g s) (hr : WeakHarmonic r s) :
    SH (fun x => call (f x) (g x) (r x)) s

/-- A surface, a target. For holes on every component. -/
structure FillingLaws (P : I → Port S) (X : Type*) [MetricSpace X] [WSpace X]
    [Lattice X] [Book X] [Nonempty X] : Prop where
  fill (a : I → X) : Filled P a (SurfaceEnergy.fill P a)
  unique {a : I → X} {f : S → X} (hf : Filled P a f) : f = SurfaceEnergy.fill P a
  dist_le {a b : I → X} {d : ℝ} (h : ∀ i, dist (a i) (b i) ≤ d) (x : S) :
    dist (SurfaceEnergy.fill P a x) (SurfaceEnergy.fill P b x) ≤ d
  strip {a b : I → X} {d : ℝ} (h : ∀ i, Strip (a i) (b i) d) (x : S) :
    Strip (SurfaceEnergy.fill P a x) (SurfaceEnergy.fill P b x) d

/-- Local Lipschitz with respect to any coordinates. The multiplier is uniform
in the target and data. -/
def LipschitzFilling.{u} (P : I → Port S) : Prop :=
  ∀ (t : Tile S), ∀ z ∈ t.source, ∃ C : ℝ, 0 < C ∧ ∃ k ∈ 𝓝 z,
    ∀ {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
        [Lattice X] [Book X] [Priced X] [WOrder X] [Nonempty X] {a : I → X} {R : ℝ}
        (_ : 0 ≤ R) (_ : ∀ i j, Strip (a i) (a j) R),
      ∀ x ∈ k, ∀ y ∈ k, Strip (SurfaceEnergy.fill P a (t x)) (SurfaceEnergy.fill P a (t y)) (C * R * dist x y)

/-- Unary naturality (e.g., invertible register transformations),
binary naturality (e.g., tensors). To read as commuting with
interpolations on holed surfaces, apply with uniqueness;
to read as commuting with disk interpolations, apply disk
recognition (already the rule for `WeakHarmonic f` with given boundary).
-/
structure Naturality (X : Type*) (Y : Type*) (Z : Type*)
    [MetricSpace X] [WSpace X] [MetricSpace Y] [WSpace Y] [MetricSpace Z] [WSpace Z] : Prop where
  constant {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] (x : X) (s : Set S) :
    WeakHarmonic (fun _ => x) s
  constant_hole {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {I : Type} (P : I → Port S) (x : X) :
    Filled P (fun _ => x) (fun _ => x)
  unary {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : X → Y} (hp : WMap p) {f : S → X} {s : Set S} (hf : WeakHarmonic f s) :
    WeakHarmonic (p ∘ f) s
  unary_hole {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {I : Type} {P : I → Port S}
    {p : X → Y} (hp : WMap p) {a : I → X} {f : S → X} (hf : Filled P a f) :
    Filled P (p ∘ a) (p ∘ f)
  binary {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : X → Y → Z} (hp : WMap₂ p)
    {f : S → X} {g : S → Y} {s : Set S} (hf : WeakHarmonic f s) (hg : WeakHarmonic g s) :
    WeakHarmonic (fun x => p (f x) (g x)) s
  binary_hole {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {I : Type} {P : I → Port S}
    {p : X → Y → Z} (hp : WMap₂ p)
    {a : I → X} {b : I → Y} {f : S → X} {g : S → Y} (hf : Filled P a f) (hg : Filled P b g) :
    Filled P (fun i => p (a i) (b i)) (fun x => p (f x) (g x))

structure Mirror.{u,v,w} : Prop where
  lace : ScoreVariables.{u}
  region
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {I : Type} [Finite I] {P : I → Port S} (hp : Legal P) :
    interior (SurfaceEnergy.sea P) = ocean P ∧
      ∀ i, interior (P i).disk = (P i).core ∧
           frontier (P i).disk = range ((P i).read 0) ∧
           frontier (P i).disk ⊆ (P i).disk
  natural
    (X : Type u) [MetricSpace X] [WSpace X]
    (Y : Type v) [MetricSpace Y] [WSpace Y]
    (Z : Type w) [MetricSpace Z] [WSpace Z] :
    Naturality X Y Z
  image
    (X : Type u) [MetricSpace X] [WSpace X] [Lattice X] [Book X]
    [CompleteSpace X] [Priced X] [WOrder X] :
    ImageLaw X
  sea
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {I : Type} [Finite I] {P : I → Port S} (hp : Legal P) (hl : Loaded P) :
    LipschitzFilling.{u} P ∧ ∀
      (X : Type u) [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]
      [Lattice X] [Book X] [Priced X] [WOrder X] [Nonempty X],
      FillingLaws P X

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
