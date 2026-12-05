module

public import OAI.Yamabe.Manifolds.Space.Smoothness

namespace OAI

/-!
# Atlases

A chart (`Patch X Y`) identifies an open set in `X` with a subset of `Y`.
We use charts to construct manifolds (without parameters; with possibly
rough boundaries).

* `p : Patch X Y`: raw data of source, forward, backward map.
* `p.Topological`: a homeomorphism onto image.
* `p.Compatible n`: also, smooth both ways.
* `p.Fits n q`: transition from `p` to `q` smooth.
* `BasedAtlas n (c : X → Patch X E)`: atlas based by a chart choice
  for each point. The model space `E` is a normed space.
* `SmoothAtlas n (A : Set (Patch X E))`: atlas with charts in `A`.

See `OAI.Yamabe.Manifolds.AtlasConstruction` for construction of the manifold structure.
-/

@[expose] public section

open Set Filter Topology

namespace Yamabe.Manifolds

/-- Raw chart data: source set and maps both directions. Target set derived. -/
structure Patch (X Y : Type*) where
  source : Set X
  forward : X → Y
  inverse : Y → X

variable {X Y Z E : Type*}

namespace Patch

def tgt (p : Patch X Y) : Set Y := p.forward '' p.source

/-- Domain of transition. -/
def overlap (p : Patch X Y) (q : Patch X Z) : Set Y :=
  p.tgt ∩ p.inverse ⁻¹' q.source

section
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- A topological chart: identifies open source with image. -/
structure Topological (p : Patch X Y) : Prop where
  isOpen : IsOpen p.source
  left : LeftInvOn p.inverse p.forward p.source
  continuous_forward : ContinuousOn p.forward p.source
  continuous_inverse : ContinuousOn p.inverse p.tgt

/-- A smooth chart between spaces. -/
structure Compatible [Space X] [Space Y] (p : Patch X Y) (n : ℕ∞) : Prop extends Topological p where
  smoothOn_forward : SmoothOn n p.forward p.source
  smoothOn_inverse : SmoothOn n p.inverse p.tgt

/-- A regular topological chart into a normed space: its image has
unique derivative and dense interior. -/
structure Regular [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Patch X E) :
    Prop extends Topological p where
  uniqueDiff : UniqueDiffOn ℝ p.tgt
  denseInterior : p.tgt ⊆ closure (interior p.tgt)

end

/-- One-direction compatibility: transition from `p` to `q` smooth. -/
def Fits [TopologicalSpace Y] [Space Y] [TopologicalSpace Z] [Space Z]
    (p : Patch X Y) (n : ℕ∞) (q : Patch X Z) : Prop :=
  SmoothOn n (q.forward ∘ p.inverse) (p.overlap q)

end Patch

section
variable [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Atlas via a chart assigned to each point. -/
structure BasedAtlas (n : ℕ∞) (c : X → Patch X E) : Prop where
  mem (x : X) : x ∈ (c x).source
  regular (x : X) : (c x).Regular
  fits (x y : X) : (c x).Fits n (c y)

/-- Atlas via a covering set of compatible charts. -/
structure SmoothAtlas (n : ℕ∞) (A : Set (Patch X E)) : Prop where
  cover (x : X) : ∃ p ∈ A, x ∈ p.source
  regular : ∀ p ∈ A, p.Regular
  fits : ∀ p ∈ A, ∀ q ∈ A, p.Fits n q

variable {n : ℕ∞} {A : Set (Patch X E)}

noncomputable def SmoothAtlas.base (h : SmoothAtlas n A) (x : X) : Patch X E :=
  (h.cover x).choose

theorem SmoothAtlas.base_mem (h : SmoothAtlas n A) (x : X) : h.base x ∈ A :=
  (h.cover x).choose_spec.1

theorem SmoothAtlas.based (h : SmoothAtlas n A) : BasedAtlas n h.base where
  mem x := (h.cover x).choose_spec.2
  regular x := h.regular _ (h.base_mem x)
  fits x y := h.fits _ (h.base_mem x) _ (h.base_mem y)

end

/-! ### Topological chart API -/

namespace Patch

variable {p : Patch X Y} {x : X}

theorem maps_forward (p : Patch X Y) : MapsTo p.forward p.source p.tgt := mapsTo_image ..

/-- Change source by intersection (typically with an open set). -/
def restr (p : Patch X Y) (s : Set X) : Patch X Y :=
  ⟨p.source ∩ s, p.forward, p.inverse⟩

/-- Compose charts. -/
def trans (p : Patch X Y) (q : Patch Y Z) : Patch X Z :=
  ⟨p.source ∩ p.forward ⁻¹' q.source, q.forward ∘ p.forward, p.inverse ∘ q.inverse⟩

theorem tgt_trans (p : Patch X Y) (q : Patch Y Z) :
    (p.trans q).tgt = q.forward '' (p.tgt ∩ q.source) := by
  change (q.forward ∘ p.forward) '' (p.source ∩ p.forward ⁻¹' q.source) = _
  rw [image_comp, image_inter_preimage]
  rfl

namespace Topological

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem maps_inverse (h : p.Topological) : MapsTo p.inverse p.tgt p.source := by
  rintro _ ⟨x, hx, rfl⟩
  rwa [h.left hx]

theorem right (h : p.Topological) : RightInvOn p.inverse p.forward p.tgt := by
  rintro _ ⟨x, hx, rfl⟩
  rw [h.left hx]

theorem overlap_eq (h : p.Topological) (q : Patch X Z) :
    p.overlap q = p.forward '' (p.source ∩ q.source) := by
  ext y
  constructor
  · exact fun hy ↦ ⟨p.inverse y, ⟨h.maps_inverse hy.1, hy.2⟩, h.right hy.1⟩
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨p.maps_forward hx, show p.inverse (p.forward x) ∈ q.source by rwa [h.left hx]⟩

theorem continuousAt (h : p.Topological) (hx : x ∈ p.source) : ContinuousAt p.forward x :=
  (h.continuous_forward x hx).continuousAt (h.isOpen.mem_nhds hx)

theorem tendsto (h : p.Topological) (hx : x ∈ p.source) :
    Tendsto p.forward (𝓝 x) (𝓝[p.tgt] (p.forward x)) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.continuousAt hx,
    (h.isOpen.eventually_mem hx).mono (fun _ hz ↦ p.maps_forward hz)⟩

theorem map_nhds (h : p.Topological) (hx : x ∈ p.source) :
    map p.forward (𝓝 x) = 𝓝[p.tgt] (p.forward x) :=
  le_antisymm (h.tendsto hx) (le_map_of_right_inverse
    (eventually_mem_nhdsWithin.mono (fun _ hz ↦ h.right hz))
    (by simpa [ContinuousWithinAt, h.left hx] using h.continuous_inverse _ (p.maps_forward hx)))

theorem overlap_mem [TopologicalSpace Z] {q : Patch X Z} {y : Y}
    (h : p.Topological) (hq : q.Topological) (hy : y ∈ p.overlap q) :
    p.overlap q ∈ 𝓝[p.tgt] y :=
  inter_mem self_mem_nhdsWithin ((h.continuous_inverse y hy.1) (hq.isOpen.mem_nhds hy.2))

theorem restr (h : p.Topological) {s : Set X} (hs : IsOpen s) : (p.restr s).Topological where
  isOpen := h.isOpen.inter hs
  left _ hx := h.left hx.1
  continuous_forward := h.continuous_forward.mono inter_subset_left
  continuous_inverse := h.continuous_inverse.mono (image_mono inter_subset_left)

theorem trans [TopologicalSpace Z] {q : Patch Y Z} (h : p.Topological) (hq : q.Topological) :
    (p.trans q).Topological where
  isOpen := h.continuous_forward.isOpen_inter_preimage h.isOpen hq.isOpen
  left x hx := (congrArg p.inverse (hq.left hx.2)).trans (h.left hx.1)
  continuous_forward := hq.continuous_forward.comp (h.continuous_forward.mono inter_subset_left) (fun _ hx ↦ hx.2)
  continuous_inverse := by
    rw [tgt_trans]
    refine h.continuous_inverse.comp (hq.continuous_inverse.mono (image_mono inter_subset_right)) ?_
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    rwa [hq.left hy']

end Topological

end Patch

end Yamabe.Manifolds

end

end OAI
