module

public import OAI.Yamabe.Surgery.BlockQuotientTopology
public import OAI.Yamabe.Manifolds.AtlasDescent
public import OAI.Yamabe.Manifolds.AtlasLocalCharts
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.Yamabe.Surgery.BlockAssemblyProperties
import OAI.Yamabe.Surgery.BlockQuotientStars
import Mathlib.Topology.Metrizable.Urysohn

namespace OAI

/-! Smooth descent through a StarGlue closed gluing. -/

public section
noncomputable section

open Set Filter Topology TopologicalSpace

namespace Yamabe.Surgery.StarGlue.QuotientConditions

open Manifolds

/-- If the gluing generators are smooth germs, our smooth manifold
structure follows immediately from atlas descent. Indeed, the local deck
transformations needed by the descent criterion are obtained by transfer. -/
theorem desc {Z : Type} [TopologicalSpace Z] [Space Z] [T2Space Z]
    {G : StarGlue Z} {q : Z → G.M} (g : QuotientConditions q) {n}
    (smooth : ∀ l, ∀ x ∈ G.d l, SmoothAt n (G.f l) x) :
    ∃ s, G.K ⊆ s ∧ ChartDescent n q s := by
  let deck (x y : Z) := ∃ f : Z → Z, f x = y ∧ SmoothAt n f x ∧ q ∘ f =ᶠ[𝓝 x] q
  have trans : ∀ ⦃x y z⦄, deck x y → deck y z → deck x z := by
    rintro x y z ⟨f, rfl, hf, hef⟩ ⟨f', rfl, hf', hef'⟩
    exact ⟨f' ∘ f, rfl, hf'.comp hf, (hef'.comp_tendsto hf.continuousAt).trans hef⟩
  let s := interior {x | LocalHomeomorphismAt q x ∧ ∀ y ∈ G.K, q x = q y → deck x y ∧ deck y x}
  have sub : G.K ⊆ s := by
    intro x hx
    apply mem_interior_iff_mem_nhds.2
    refine (g.lh hx).eventually.and (g.transfer deck trans ?_ ?_ hx)
    · exact fun _ _ => Eventually.of_forall fun _ => ⟨id, rfl, smoothAt_id, .rfl⟩
    · intro l y hy
      filter_upwards [(smooth l y hy).eventually, (g.step hy).eventuallyEq_nhds] with z hz he
      exact ⟨_, rfl, hz, he⟩
  refine ⟨s, sub, {
    isOpen := isOpen_interior
    cover := ?_
    localHomeomorphismAt := fun _ hx => (interior_subset hx).1
    trans := ?_ }⟩
  · apply eq_univ_iff_forall.mpr
    intro m
    obtain ⟨x, hx, rfl⟩ := g.surjective m
    exact ⟨_, sub hx, rfl⟩
  · intro x hx y hy he
    obtain ⟨z, hz, hz'⟩ := g.surjective (q y)
    exact trans ((interior_subset hx).2 z hz (he.trans hz'.symm)).1
      ((interior_subset hy).2 z hz hz'.symm).2

end Yamabe.Surgery.StarGlue.QuotientConditions

namespace Yamabe.Surgery.BlockGluing
open Manifolds

/- Changing model after descent to normalize dimension. The smooth
structure itself is unaffected; we just transport the chart data.
All parameters explicit where necessary to avoid two Model instances. -/

variable {X E F : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (e : E ≃L[ℝ] F)

@[implicit_reducible] def rechart : Model X F where
  coord x := e ∘ coord x
  mark := Model.mark
  fromCoords x p := fromCoords x p ∘ e.symm

theorem regular_rechart {n} [a : RegularModel X n] :
    @RegularModel X _ _ F (rechart e) _ _ n := by
  refine @RegularModel.mk X _ _ F (rechart e) _ _ n ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact a.mem
  · exact a.isOpen
  · intro x y hy
    change fromCoords x _ (e.symm (e (coord x y))) = y
    rw [e.symm_apply_apply]
    exact a.leftInv _ hy
  · intro x
    have h : Smooth n e := .of_contDiff e.contDiff
    exact h.comp_smoothOn (a.smoothOn_coord x)
  · intro x
    let π (p : Param (Space.parameters X) × F) := (p.1, e.symm p.2)
    have h : Smooth n π := smooth_fst.prodMk ((Smooth.of_contDiff e.symm.contDiff).comp smooth_snd)
    refine (a.smoothOn_chartInverse x).comp h.smoothOn ?_
    rintro _ ⟨y, hy, rfl⟩
    change (_, e.symm (e (coord x y))) ∈ _
    rw [e.symm_apply_apply]
    exact ⟨_, hy, rfl⟩
  · intro x y
    change UniqueDiffOn ℝ ((e ∘ coord x) '' (chartSource x ∩ leafSet y))
    rw [image_comp]
    exact e.uniqueDiffOn_image (a.uniqueDiff x y)
  · intro x y
    let s := chartSource x ∩ leafSet y
    let t := (e.toHomeomorph ∘ coord x) '' s
    change t ⊆ closure (interior t)
    unfold t
    rw [image_comp, ← Homeomorph.image_interior, ← Homeomorph.image_closure]
    exact image_mono (a.denseInterior x y)

theorem full_rechart [a : Boundaryless X] :
    @Boundaryless X _ _ F (rechart e) _ := by
  refine @Boundaryless.mk X _ _ F (rechart e) _ ?_
  · intro x
    change (e ∘ coord x) '' (chartSource x ∩ leafSet x) ∈ 𝓝 (e (coord x x))
    rw [image_comp]
    exact e.isOpenMap.image_mem_nhds (a.inside x)

end Yamabe.Surgery.BlockGluing

end
end
end OAI

namespace OAI

/-!
# Constructing the smooth quotient

Apply StarGlue topology theorem to the certified gluing; lift to
smooth structure by the descent criterion.
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace Yamabe.Surgery.BlockGluing
open StarGlue Manifolds BlockPoint

public theorem construct : Nonempty BlockQuotient := by
  have nonempty_core : core.Nonempty :=
    ⟨_, center_core (x := 0) ⟨rfl, rfl⟩ (DevelopedSector.first 0)⟩
  obtain ⟨q, g⟩ := full.exists_good nonempty_core
  obtain ⟨s, hs, d⟩ := g.desc smooth
  let := d.space
  let := d.model
  let := d.reg
  let := d.full
  let e : TangentFiber BlockPoint ≃L[ℝ] Rn 4 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨{
    manifold := glue.M
    t2 := g.t2
    second := g.second
    compact := glue.compact isCompact_core
    plain := d.plain
    model := rechart e
    reg := regular_rechart e
    full := full_rechart e
    blockMap := q
    blockMap_surjective := g.surjective
    la_blockMap hx := d.localDiffeomorphismAt (hs hx)
    blockMap_eq_iff hx hy := (g.eq_iff hx hy).trans rel_iff
    blockMap_step {e} _ hx := g.step (l := plus e) hx
    blockMap_stepInv {e} _ hx := g.step (l := minus e) hx
    blockMap_transfer p trans refl fw bw _ hx :=
      g.transfer p trans refl (by rintro (e | e); exact fw e; exact bw e) hx
    blockMap_interior hx hy := g.eq_centers (interior_centers hx) rfl hy
    blockMap_firstSingle hx hy := g.eq_centers (first_centers hx) (Or.inl rfl) hy
    blockMap_secondSingle hx hy := g.eq_centers (second_centers hx) (Or.inl rfl) hy

    blockMap_developedSector := developedSector_eq g
    blockMap_petal_germ := developedSector_germ g
    blockMap_developedSector_germ_fiber := developedSector_germ_fiber g
    blockMap_sector_eq_iff := sector_eq_iff g
    blockMap_sector_fan := sector_fan g
    blockMap_sector_inj := sector_injective g
    blockMap_sector_zero := sector_zero g
  }⟩

end Yamabe.Surgery.BlockGluing

end
end OAI

namespace OAI

namespace Yamabe.Surgery

public theorem blockQuotient_exists : Nonempty BlockQuotient :=
  BlockGluing.construct

end Yamabe.Surgery

end OAI

namespace OAI

public section
noncomputable section
namespace Yamabe.Surgery

open Set Filter Topology TopologicalSpace BlockPoint Manifolds

def BlockQuotient.chosen : BlockQuotient := blockQuotient_exists.some

/-- Smooth manifold obtained by the closed-block identifications. -/
@[expose] def blockManifold : Type := BlockQuotient.chosen.manifold

instance : TopologicalSpace blockManifold := BlockQuotient.chosen.topo
instance : T2Space blockManifold := BlockQuotient.chosen.t2
instance : SecondCountableTopology blockManifold := BlockQuotient.chosen.second
instance : CompactSpace blockManifold := BlockQuotient.chosen.compact
instance : Space blockManifold := BlockQuotient.chosen.space
instance : Model blockManifold (Rn 4) := BlockQuotient.chosen.model
instance : Unparameterized blockManifold := BlockQuotient.chosen.plain
instance : RegularModel blockManifold ⊤ := BlockQuotient.chosen.reg
instance : Boundaryless blockManifold := BlockQuotient.chosen.full
instance : MeasurableSpace blockManifold := borel _
instance : BorelSpace blockManifold := ⟨rfl⟩

/-- Closed block projection, extended to the ambient manifold. -/
def blockMap : BlockPoint → blockManifold := BlockQuotient.chosen.blockMap

instance : Inhabited blockManifold := ⟨blockMap default⟩

theorem blockMap_surjective (x : blockManifold) : ∃ y ∈ core, blockMap y = x :=
  BlockQuotient.chosen.blockMap_surjective x

theorem localDiffeomorphismAt_blockMap {x} (hx : x ∈ core) : LocalDiffeomorphismAt ⊤ blockMap x :=
  BlockQuotient.chosen.la_blockMap hx

theorem blockMap_eq_iff {x y} (hx : x ∈ core) (hy : y ∈ core) :
    blockMap x = blockMap y ↔ Relation.EqvGen Step x y :=
  BlockQuotient.chosen.blockMap_eq_iff hx hy

theorem blockMap_step {e x} (hx : x ∈ firstFace e) :
    blockMap ∘ step e =ᶠ[𝓝 x] blockMap :=
  BlockQuotient.chosen.blockMap_step hx

theorem blockMap_stepInv {e : Seam} {x} (hx : x ∈ secondFace e.dst) :
    blockMap ∘ stepInv e =ᶠ[𝓝 x] blockMap :=
  BlockQuotient.chosen.blockMap_stepInv hx

theorem blockMap_transfer (p : BlockPoint → BlockPoint → Prop)
    (trans : ∀ ⦃x y z⦄, p x y → p y z → p x z)
    (refl : ∀ x ∈ core, ∀ᶠ z in 𝓝 x, p z z)
    (fw : ∀ e, ∀ x ∈ firstFace e, ∀ᶠ z in 𝓝 x, p z (step e z))
    (bw : ∀ e : Seam, ∀ x ∈ secondFace e.dst, ∀ᶠ z in 𝓝 x, p z (stepInv e z))
    {x} (hx : x ∈ core) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ core, blockMap z = blockMap y → p z y ∧ p y z :=
  BlockQuotient.chosen.blockMap_transfer p trans refl fw bw hx

theorem blockMap_interior {x y} (hx : x ∈ interior core) (hy : y ∈ core) :
    blockMap x = blockMap y ↔ x = y :=
  BlockQuotient.chosen.blockMap_interior hx hy

theorem blockMap_firstSingle {e x y} (hx : x ∈ firstSingle e) (hy : y ∈ core) :
    blockMap x = blockMap y ↔ x = y ∨ step e x = y :=
  BlockQuotient.chosen.blockMap_firstSingle hx hy

theorem blockMap_secondSingle {e : Seam} {x y} (hx : x ∈ secondSingle e.dst) (hy : y ∈ core) :
    blockMap x = blockMap y ↔ x = y ∨ stepInv e x = y :=
  BlockQuotient.chosen.blockMap_secondSingle hx hy

theorem blockMap_developedSector (p : DevelopedSector) {x : CornerCoord} (hx : x.OnCore) {z}
    (hz : z ∈ core) :
    blockMap (developedSectorMap p x) = blockMap z ↔
      ∃ q : DevelopedSector, q.fan = p.fan ∧ developedSectorMap q x = z :=
  BlockQuotient.chosen.blockMap_developedSector p hx hz

theorem blockMap_developedSector_germ {p q : DevelopedSector} (h : p.fan = q.fan)
    {x : CornerCoord} (hx : x.OnCore) :
    blockMap ∘ developedSectorMap p =ᶠ[𝓝 x] blockMap ∘ developedSectorMap q :=
  BlockQuotient.chosen.blockMap_petal_germ h hx

theorem blockMap_developedSector_germ_fiber (p : DevelopedSector) {x : CornerCoord} (hx : x.OnCore) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ core,
      blockMap (developedSectorMap p y) = blockMap z ↔
        ∃ q : DevelopedSector, q.fan = p.fan ∧ developedSectorMap q y = z :=
  BlockQuotient.chosen.blockMap_developedSector_germ_fiber p hx

theorem blockMap_sector_eq_iff {p q : DevelopedSector} {x y : CornerCoord}
    (hx : x.OnCore) (hy : y.OnCore) :
    blockMap (developedSectorMap p x) = blockMap (developedSectorMap q y) ↔
      p.fan = q.fan ∧ (x = y ∨ p.fan = 4 ∧ x = y.deck) :=
  BlockQuotient.chosen.blockMap_sector_eq_iff hx hy

theorem blockMap_sector_fan {s t : Sector} {x y : CornerCoord}
    (hx : x.OnCore) (hy : y.OnCore)
    (e : blockMap (sectorMap s x) = blockMap (sectorMap t y)) :
    s.fan = t.fan :=
  BlockQuotient.chosen.blockMap_sector_fan hx hy e

theorem blockMap_sector_injective {s : Sector} (hs : s.fan ≠ 4) {x y : CornerCoord}
    (hx : x.OnCore) (hy : y.OnCore)
    (e : blockMap (sectorMap s x) = blockMap (sectorMap s y)) :
    x = y :=
  BlockQuotient.chosen.blockMap_sector_inj hs hx hy e

theorem blockMap_sector_zero {s t : Sector} (h : s.fan = t.fan) :
    blockMap (sectorMap s 0) = blockMap (sectorMap t 0) :=
  BlockQuotient.chosen.blockMap_sector_zero h

theorem blockMap_injOn : InjOn blockMap (interior core) :=
  fun _ hx _ hy => (blockMap_interior hx (interior_subset hy)).1

end Yamabe.Surgery

end

end

end OAI
