module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedPieces

/-!
# Backing for primitive semantics

Converse: suppose we specify a primitive by just piece totals (so additivity
makes them sums of triangle values). Given just a few of its properties,
we can express these totals via a `Form.Valid`, including its canonical
extension to densities.

See MeshCosts card.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh Filter
open scoped Topology NNReal ContDiff

def Good (g : ℂ → Op) : Prop :=
  ContDiffOn ℝ ∞ g patch ∧ ∀ z ∈ patch, 0 < (g z).det

/-- Weak version of a primitive specified by totals on triangles,
with sign convention as in `signed`.

* Only require bound by area for flat metric.
* Weak additivity clause. If cutting a standard flat triangle into smaller
  triangles by positive similarities, this is possible with some smooth
  coframes on the new faces (normally, they'd just be the pulled-back ones).
-/
structure Totals {X : Type*} [MetricSpace X] [WSpace X] [Space X]
    (b : (ℂ → Op) → (ℂ → X) → ℝ) : Prop where
  congr {g : ℂ → Op} (hg : Good g)
    {f k : ℂ → X} {L : ℝ≥0} (hf : LipschitzOnWith L f patch) (h : EqOn f k patch) :
    b g f = b g k
  flat {f : ℂ → X} {L : ℝ≥0} (hf : LipschitzOnWith L f patch) :
    |b (fun _ => 1) f| ≤ mapArea f patch
  closed
    {ι : Type} [Finite ι]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} (hp : M.Realizes g p)
    (f : S → X) {L : ℝ≥0} (hf : FaceLip L (fun j => f ∘ p j)) :
    ∑' j, M.sign j * b (g j) (f ∘ p j) =
      (SurfaceEnergy.cost f).toReal - ∑' j, energy (g j) (f ∘ p j) patch
  cut
    {ι : Type} [Finite ι] (p : ι → ℂ → ℂ)
    (hp : ∀ j, ∃ a c : ℂ, c ≠ 0 ∧ ∀ z, p j z = a + c * z)
    (ht : (⋃ j, p j '' patch) = patch)
    (hd : Pairwise fun i j => Disjoint (p i '' interior patch) (p j '' interior patch))
    {f : ℂ → X} {L : ℝ≥0} (hf : LipschitzOnWith L f patch) :
    ∃ g : Cloth ι, Cloth.Smooth g ∧ b (fun _ => 1) f = ∑' j, b (g j) (f ∘ p j)

/-- Signed mass on a subset of the piece. -/
def weight {X : Type*} (B : Form X) {ι : Type} (M : Mesh ι) (f : ι → ℂ → X)
    {S : Type} (p : ι → ℂ → S) (s : Set S) : ℝ :=
  ∑' j, M.sign j * B.total (f j) (patch ∩ (p j ⁻¹' s))

universe u v

class Seal : Prop where
  converse
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {b : (ℂ → Op) → (ℂ → X) → ℝ} (h : Totals b) :
    ∃ B : Form X, B.Valid ∧
      ∀ ⦃g : ℂ → Op⦄, Good g → ∀ ⦃f : ℂ → X⦄ ⦃L : ℝ≥0⦄,
        LipschitzOnWith L f patch → b g f = B.total f patch
  measures
    {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {B : Form X} (h : B.Local)
    {ι : Type} [Finite ι] (M : Mesh ι) {f : ι → ℂ → X} {L : ℝ≥0} (hf : FaceLip L f)
    {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (p : ι → ℂ → S) (hp : ∀ j, ContinuousOn (p j) patch) :
    weight B M f p univ = signed B M f ∧ weight B M f p ∅ = 0 ∧
      ∀ s : ℕ → Set S, (∀ n, MeasurableSet (s n)) → Pairwise (fun i j => Disjoint (s i) (s j)) →
        HasSum (fun n => weight B M f p (s n)) (weight B M f p (⋃ n, s n))
  average
    {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {B : Form X} (h : B.Local) (G : Subgroup (X ≃ᵢ X)) [Finite G]
    {ι : Type} [Finite ι] (M : Mesh ι) {f : ι → ℂ → X} {L : ℝ≥0} (hf : FaceLip L f) :
    let C : Form X := ⟨fun a z => (∑' g : G, B.beta (g.1 ∘ a) z) / Nat.card G⟩
    signed C M f = (∑' g : G, signed B M (fun j => g.1 ∘ f j)) / Nat.card G

/-- Cross-target reality of preserving a primitive. -/
class Sealed : Prop where
  criterion
    {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [Space Y] [CompleteSpace Y] [Nonempty Y]
    {B : Form X} {D : Form Y} (h : B.Local) (h' : D.Local) {g : X → Y} (hg : Isometry g) :
    B.MapsTo D g ↔ ∀ ⦃f : ℂ → X⦄ ⦃L : ℝ≥0⦄, LipschitzOnWith L f patch →
      D.total (g ∘ f) patch = B.total f patch
  congr
    {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [Space Y] [CompleteSpace Y] [Nonempty Y]
    {B : Form X} {D : Form Y} (h : B.Local) (h' : D.Local)
    {g : X → Y} (hg : Isometry g) (hm : B.MapsTo D g)
    (neg : Bool) {c : ℂ → Op} (hc : Good c)
    {f : ℂ → X} {L : ℝ≥0} (hf : LipschitzOnWith L f patch)
    {k : ℂ → Y} (hk : EqOn k (g ∘ f) patch) :
    D.total k patch = B.total f patch ∧ D.faceJ neg c k = B.faceJ neg c f

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
