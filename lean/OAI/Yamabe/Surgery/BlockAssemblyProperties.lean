module

public import OAI.Yamabe.Surgery.BlockPoint.SeamStepData
public import OAI.Yamabe.Surgery.BlockPoint.BasicInstances
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
public import OAI.Yamabe.Manifolds.Model
public import OAI.Yamabe.Rn.Coordinates

namespace OAI

public section
noncomputable section
namespace Yamabe.Surgery

open Set Filter Topology TopologicalSpace BlockPoint Manifolds

namespace BlockPoint

/-- One closed-face identification step. -/
@[expose] def Step (x y : BlockPoint) : Prop := ∃ e, x ∈ firstFace e ∧ step e x = y

/-- Block parametrization near a corner, using developed coordinates for one petal. -/
@[expose] def developedSectorMap (p : DevelopedSector) (x : CornerCoord) : BlockPoint :=
  sectorMap p.sector (p.develop x)

end BlockPoint

/-- Specification of the smooth manifold obtained by the closed-block identifications.
Used to package the construction. The block quotient is defined in `OAI.Yamabe.Surgery.BlockAssembly`. -/
structure BlockQuotient where
  manifold : Type
  [topo : TopologicalSpace manifold]
  [t2 : T2Space manifold]
  [second : SecondCountableTopology manifold]
  [compact : CompactSpace manifold]
  [space : Space manifold]
  [model : Model manifold (Rn 4)]
  [plain : Unparameterized manifold]
  [reg : RegularModel manifold ⊤]
  [full : Boundaryless manifold]
  blockMap : BlockPoint → manifold
  blockMap_surjective (x : manifold) : ∃ y ∈ core, blockMap y = x
  la_blockMap {x} (hx : x ∈ core) : LocalDiffeomorphismAt ⊤ blockMap x
  blockMap_eq_iff {x y} (hx : x ∈ core) (hy : y ∈ core) :
        blockMap x = blockMap y ↔ Relation.EqvGen Step x y
  blockMap_step {e x} (hx : x ∈ firstFace e) :
        blockMap ∘ step e =ᶠ[𝓝 x] blockMap
  blockMap_stepInv {e : Seam} {x} (hx : x ∈ secondFace e.dst) :
        blockMap ∘ stepInv e =ᶠ[𝓝 x] blockMap
  blockMap_transfer (p : BlockPoint → BlockPoint → Prop)
        (trans : ∀ ⦃x y z⦄, p x y → p y z → p x z)
        (refl : ∀ x ∈ core, ∀ᶠ z in 𝓝 x, p z z)
        (fw : ∀ e, ∀ x ∈ firstFace e, ∀ᶠ z in 𝓝 x, p z (step e z))
        (bw : ∀ e : Seam, ∀ x ∈ secondFace e.dst, ∀ᶠ z in 𝓝 x, p z (stepInv e z))
        {x} (hx : x ∈ core) :
        ∀ᶠ z in 𝓝 x, ∀ y ∈ core, blockMap z = blockMap y → p z y ∧ p y z
  blockMap_interior {x y} (hx : x ∈ interior core) (hy : y ∈ core) :
        blockMap x = blockMap y ↔ x = y
  blockMap_firstSingle {e x y} (hx : x ∈ firstSingle e) (hy : y ∈ core) :
        blockMap x = blockMap y ↔ x = y ∨ step e x = y
  blockMap_secondSingle {e : Seam} {x y} (hx : x ∈ secondSingle e.dst) (hy : y ∈ core) :
        blockMap x = blockMap y ↔ x = y ∨ stepInv e x = y
  blockMap_developedSector (p : DevelopedSector) {x : CornerCoord} (hx : x.OnCore) {z} (hz : z ∈ core) :
        blockMap (developedSectorMap p x) = blockMap z ↔
          ∃ q : DevelopedSector, q.fan = p.fan ∧ developedSectorMap q x = z
  blockMap_petal_germ {p q : DevelopedSector} (h : p.fan = q.fan)
        {x : CornerCoord} (hx : x.OnCore) :
        blockMap ∘ developedSectorMap p =ᶠ[𝓝 x] blockMap ∘ developedSectorMap q
  blockMap_developedSector_germ_fiber (p : DevelopedSector) {x : CornerCoord} (hx : x.OnCore) :
        ∀ᶠ y in 𝓝 x, ∀ z ∈ core,
          blockMap (developedSectorMap p y) = blockMap z ↔
            ∃ q : DevelopedSector, q.fan = p.fan ∧ developedSectorMap q y = z
  blockMap_sector_eq_iff {p q : DevelopedSector} {x y : CornerCoord}
        (hx : x.OnCore) (hy : y.OnCore) :
        blockMap (developedSectorMap p x) = blockMap (developedSectorMap q y) ↔
          p.fan = q.fan ∧ (x = y ∨ p.fan = 4 ∧ x = y.deck)
  blockMap_sector_fan {s t : Sector} {x y : CornerCoord}
        (hx : x.OnCore) (hy : y.OnCore)
        (e : blockMap (sectorMap s x) = blockMap (sectorMap t y)) :
        s.fan = t.fan
  blockMap_sector_inj {s : Sector} (hs : s.fan ≠ 4) {x y : CornerCoord}
        (hx : x.OnCore) (hy : y.OnCore)
        (e : blockMap (sectorMap s x) = blockMap (sectorMap s y)) :
        x = y
  blockMap_sector_zero {s t : Sector} (h : s.fan = t.fan) :
        blockMap (sectorMap s 0) = blockMap (sectorMap t 0)

end Yamabe.Surgery

end

end

end OAI
