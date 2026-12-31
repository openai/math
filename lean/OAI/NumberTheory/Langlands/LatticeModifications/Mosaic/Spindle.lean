module

public import OAI.NumberTheory.Langlands.LatticeModifications.Polygon.Lay
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Thread

/-!
# Tile flags track the normalized paths
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace Mosaic

section
variable (p k) [Finite E] [Grass.API] (a : Mosaic w) (b : a.Block)

def spindle : a.tile p k ⟶ FlagB (latSpace.red p k n b.val.factor) b.val.wt :=
  a.thread p k ≫ a.tassel _ b

def spoolTip : a.tile p k ⟶ lat p k n :=
  a.spindle p k b ≫ FlagB.π _ _ ≫ pi.π _ b.val.factor

lemma spoolTip_base :
    a.spoolTip p k b = a.tileBase p k ≫ pi.π _ b.val.factor := by
  rw [← a.thread_base p k]
  rfl

lemma spoolTip_orbit :
    a.spoolTip p k b = a.tileChain p k ≫ b.val.orbit p k 0 := by
  rw [spoolTip_base]
  exact hom_ext fun _ x => (Polygon.orbit_tile a b.2 x).symm

lemma spoolTip_wake :
    a.spoolTip p k b = a.tileChain p k ≫ b.val.wake p k := by
  rw [spoolTip_base]
  exact hom_ext fun _ x => (Polygon.wake_tile a b.2 x).symm

end
variable [Finite E] [Grass.API] [PerfectRing A p]
    (a : Mosaic w) (b : a.Block)

omit [Finite E] [Grass.API] in
private lemma spin (L : Lats p n E A) (F : a.LFlags L)
    (z : FlagB (latSpace.red p k n b.val.factor) b.val.wt A)
    (hz : z = ⟨L.pt,latSpace.flags _ rfl (F b)⟩)
    {M : Lat p n A} (hm : M.pt = z.1 b.val.factor)
    (v) (x : M.sub) :
    x.val ∈ (b.val.arcLat F.tile.val v).sub ↔ lat.residue hm x ∈ z.2.F v := by
  subst z
  obtain rfl : M = L b.val.factor := Lat.pt_bijective.1 hm
  have h := congrFun ((b.val.orbit_normPath (toChain F)).trans
    ((assembled_toChain F).block b)) v
  change _ ∈ (b.val.arcLat (toChain F).pt v).sub ↔
    _ ∈ (latSpace.flags b.val.factor rfl (F b)).F v
  rw [h,← lat.redEquiv_red]
  exact ((tracks_flagPath _ _).mem x).trans
    (latSpace.mem_flags b.val.factor rfl (F b) _ v).symm

lemma spindle_track (y : a.tile p k A) (v)
    (x : (lat.lattice ((a.spoolTip p k b).app y)).sub) :
    x.val ∈ (b.val.arcLat y.val v).sub ↔
      lat.residue (lat.pt_lattice ((a.spoolTip p k b).app y)) x ∈
        ((a.spindle p k b).app y).2.F v := by
  obtain ⟨L,F,rfl⟩ := a.tile_present y
  exact spin a b L F _ (by rw [spindle,comp_app,a.thread_app F rfl]; rfl)
    (lat.pt_lattice ((a.spoolTip p k b).app F.tile)) v x

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
