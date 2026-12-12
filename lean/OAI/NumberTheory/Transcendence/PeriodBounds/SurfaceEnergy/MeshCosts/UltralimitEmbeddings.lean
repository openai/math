module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PolynomialGrowth
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitCenters

/-!
# Cost transfer API: primitives for embeddings into ultralimits;
averaging for commuting symmetries

For *Arithmetic estimates* §E.9.

`Mirrors`: Given W-isometric embedding into an ultralimit represented by
short maps, we can select a primitive on the subspace with the following
properties.

* Any symmetry asymptotically realized by isometries preserving the input
  primitives will preserve this primitive.
* Cost convergence on triangles and on the whole `Coast` (for compatible
  flat bundles).

`Diamond`: Starting with a primitive, we can get a primitive invariant under
a commutative monoid of symmetries. We keep invariance already attained
under other isometries commuting with these symmetries. When all translates
give a particular field a fixed cost, so does the output.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh Filter
open scoped ENNReal NNReal Topology

universe u v w

structure Mirrors
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    {κ : Type v} {Y : κ → Type w} [∀ i, MetricSpace (Y i)]
    (B : ∀ i, Form (Y i)) (U : Ultrafilter κ)
    (h : ∀ i, X → Y i) (D : Form X) : Prop where
  valid : D.Valid
  actions (a : X → X) (b : ∀ i, Y i → Y i)
    (hb : ∀ i, Isometry (b i)) (hb' : ∀ i, (B i).MapsTo (B i) (b i))
    (ha : ∀ x, Tendsto (fun i => dist (b i (h i x)) (h i (a x))) U (𝓝 0)) :
    D.MapsTo D a
  mesh
    {ι : Type} [Finite ι] (M : Mesh ι)
    {g : Cloth ι} (hg : Cloth.Smooth g)
    {f : ι → ℂ → X} {L : ℝ≥0} (hf : FaceLip L f) :
    Tendsto (fun i => (B i).meshJ M g (fun j => h i ∘ f j))
      U (𝓝 (D.meshJ M g f))
  coast
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {g : ConformalMetric S} {p : T → S} (hp : Coast g p)
    {ρ : deck p →* (X ≃ᵢ X)} (hρ : ∀ γ, D.MapsTo D (ρ γ))
    {f : T → X} (hf : Admissible g ρ f)
    (ψ : ∀ i, deck p →* (Y i ≃ᵢ Y i)) (hψ : ∀ i γ, (B i).MapsTo (B i) (ψ i γ))
    (he : ∀ i, Equivariant (ψ i) (h i ∘ f)) :
    Tendsto (fun i => (B i).J p (h i ∘ f)) U (𝓝 (D.J p f))

class UltralimitPullback : Prop where
  mirror
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {κ : Type v} {Y : κ → Type w}
    [∀ i, MetricSpace (Y i)] [∀ i, WSpace (Y i)] [∀ i, Space (Y i)]
    [∀ i, CompleteSpace (Y i)] [∀ i, DiskSpace (Y i)] [∀ i, PureSpace (Y i)]
    {B : ∀ i, Form (Y i)} (hB : ∀ i, (B i).Valid)
    {U : Ultrafilter κ} [UL.Free U] {o : ∀ i, Y i}
    {h : ∀ i, X → Y i} (hh : ∀ i, LipschitzWith 1 (h i))
    (e : X → UL U o) (he : Isometry e) (heW : WMap e)
    (heh : ∀ x, UL.Lim (fun i => h i x) (e x)) :
    ∃ D, Mirrors B U h D

structure Diamond
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    {G : Type v} [CommMonoid G] (a : G →* (X ≃ᵢ X))
    (B D : Form X) : Prop where
  valid : D.Valid
  symm (s) : D.MapsTo D (a s)
  keep (b : X → X) (hb : Isometry b) (h : ∀ s x, a s (b x) = b (a s x))
    (hB : B.MapsTo B b) : D.MapsTo D b
  mesh
    {ι : Type} [Finite ι] (M : Mesh ι)
    {g : Cloth ι} (hg : Cloth.Smooth g)
    {f : ι → ℂ → X} {L : ℝ≥0} (hf : FaceLip L f)
    {r : ℝ} (h : ∀ s, B.meshJ M g (fun i => a s ∘ f i) = r) :
    D.meshJ M g f = r
  coast
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {g : ConformalMetric S} {p : T → S} (hp : Coast g p)
    {ρ : deck p →* (X ≃ᵢ X)}
    (hc : ∀ γ s x, a s (ρ γ x) = ρ γ (a s x))
    (hρ : ∀ γ, B.MapsTo B (ρ γ))
    {f : T → X} (hf : Admissible g ρ f)
    {r : ℝ} (h : ∀ s, B.J p (a s ∘ f) = r) :
    D.J p f = r

class Polish : Prop where
  diamond
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {B : Form X} (hB : B.Valid)
    {G : Type v} [CommMonoid G] (a : G →* (X ≃ᵢ X)) (h : ∀ s, WMap (a s)) :
    ∃ D, Diamond a B D

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
