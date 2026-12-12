module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Inclusions

/-!
# Reading triangle surfaces componentwise

Backing for *Arithmetic estimates*.
Follows `SurfaceEnergy.MeshCosts.Thrum` and `SurfaceEnergy.MeshGluing.Silver`.
The component-open coincides with Zip's `Wing` for surfaces.
Also works without conformal data and with boundary.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity

open Set MetricMesh SurfaceMetric

variable {S : Type} [TopologicalSpace S] {ι : Type}

@[expose] public section

namespace Flakes

/-- Just `MeshGluing.Wing`, here in the discrete-components setting. -/
def wing [DiscreteTopology (ConnectedComponents S)] (a : ConnectedComponents S) :
    TopologicalSpace.Opens S :=
  ⟨ConnectedComponents.mk ⁻¹' {a},
    (isOpen_discrete {a}).preimage ConnectedComponents.continuous_coe⟩

/-- As `MeshCosts.fiberOf`. -/
def owner (p : ι → ℂ → S) (i : ι) : ConnectedComponents S :=
  ConnectedComponents.mk (p i 0)

/-- Faces assigned to a component, as in `MeshCosts.subfiber`. -/
abbrev Pack (p : ι → ℂ → S) (a : ConnectedComponents S) :=
  {i // owner p i = a}

structure Slice (M : Mesh ι) (p : ι → ℂ → S) {a : ConnectedComponents S}
    [DiscreteTopology (ConnectedComponents S)] (N : Mesh (Pack p a))
    (q : Pack p a → ℂ → wing a) : Prop where
  space : IsClosed (wing a : Set S) ∧ ConnectedSpace (wing a)
  component : N.Component M Subtype.val
  threads : Mesh.Threads Subtype.val q p Subtype.val
  presents : N.Presents q
  closed : M.Closed → N.Closed
  bounded (n) : M.Bounded n → N.Bounded n
  smooth {g : Cloth ι} : Cloth.Smooth g → Cloth.Smooth (g ∘ (Subtype.val : Pack p a → ι))
  surface [ChartedSpace ℂ S] [IsSurface S] : IsSurface (wing a)
  realizes [ChartedSpace ℂ S] [IsSurface S] {g} :
    M.Realizes g p → N.Realizes (g ∘ Subtype.val) q
  realizes_rev [ChartedSpace ℂ S] [IsSurface S] {g} :
    M.rev.Realizes g p → N.rev.Realizes (g ∘ Subtype.val) q

structure Facts (M : Mesh ι) (p : ι → ℂ → S) : Prop where
  finite : Finite (ConnectedComponents S)
  discrete : DiscreteTopology (ConnectedComponents S)
  group (i) : ∀ z ∈ patch, ConnectedComponents.mk (p i z) = owner p i
  reindex : Function.Bijective (fun t : Σ a, Pack p a => t.2.val)
  sum (f : ι → ℝ) : (∑' a, ∑' i : Pack p a, f i) = ∑' i, f i
  restrict [DiscreteTopology (ConnectedComponents S)] (a : ConnectedComponents S) :
    ∃ N q, Slice M p (a := a) N q

end Flakes

def Flakes : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S] {ι : Type} [Finite ι]
    {M : Mesh ι} {p : ι → ℂ → S}, M.Presents p → Flakes.Facts M p

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity
