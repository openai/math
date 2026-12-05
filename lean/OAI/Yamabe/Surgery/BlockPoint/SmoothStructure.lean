module

public import OAI.Yamabe.Surgery.BlockPoint.BasicInstances
public import OAI.Yamabe.Surgery.BlockPoint.Topology
public import OAI.Yamabe.Surgery.Pants.Collar
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

/-! Smooth structure on the blocks and differentials of their coordinate maps. -/

set_option autoImplicit false

public section

namespace Yamabe.Surgery.BlockPoint

open Set Filter Topology Manifolds
open Klein (width)

theorem smooth_coordinates : Smooth ⊤ coordinates := smooth_induced continuous_coordinates

theorem smooth_mk (b : Bool) : Smooth ⊤ (mk b) := by
  refine smooth_iff_fits.mpr fun _ => ⟨(continuous_mk b).continuousWithinAt, ?_, ?_⟩
  · exact ⟨id, .of_forall fun _ => continuousAt_id, .of_forall fun _ => rfl⟩
  · exact fun _ _ => ⟨fun _ a => a, Parametric.id, .of_forall fun _ => rfl⟩

theorem invLocalDiffeomorphismAt_mk (b : Bool) (x) : LocalInverseAt ⊤ (mk b) coordinates x where
  smoothAt := smooth_mk b x
  inv_smoothAt := smooth_coordinates _
  left := .of_forall fun _ => rfl
  right := (eventually_block (mk b x)).mono fun _ h => BlockPoint.ext h.symm rfl

theorem invLocalDiffeomorphismAt_coordinates (z : BlockPoint) : LocalInverseAt ⊤ coordinates
    (mk z.block) z :=
  (invLocalDiffeomorphismAt_mk z.block z.coordinates).symm

theorem localDiffeomorphismAt_mk (b : Bool) (x) : LocalDiffeomorphismAt ⊤ (mk b) x :=
    ⟨_, invLocalDiffeomorphismAt_mk b x⟩

theorem localDiffeomorphismAt_coordinates (z : BlockPoint) :
    LocalDiffeomorphismAt ⊤ coordinates z := ⟨_, invLocalDiffeomorphismAt_coordinates z⟩

theorem mem_csrc {x y : BlockPoint} :
    y ∈ chartSource x ↔ y.block = x.block ∧ y.coordinates ∈ chartSource x.coordinates := by
  change mk x.block (Model.mark x.coordinates y.coordinates) = y ↔ _
  rw [BlockPoint.ext_iff, eq_comm (a := (mk _ _).block)]
  rfl

private theorem target (x y : BlockPoint) :
    coord x '' (chartSource x ∩ leafSet y) =
      coord x.coordinates '' (chartSource x.coordinates ∩ leafSet y.coordinates) := by
  apply Subset.antisymm
  · rintro _ ⟨z, ⟨hz, h⟩, rfl⟩
    exact ⟨z.coordinates, ⟨(mem_csrc.mp hz).2, h⟩, rfl⟩
  · rintro _ ⟨z, ⟨hz, h⟩, rfl⟩
    exact ⟨mk x.block z, ⟨mem_csrc.mpr ⟨rfl, hz⟩, h⟩, rfl⟩

instance : RegularModel BlockPoint ⊤ where
  mem x := mem_csrc.mpr ⟨rfl, RegularModel.mem (n := ⊤) x.coordinates⟩
  isOpen x := by
    rw [show chartSource x = block ⁻¹' {x.block} ∩ coordinates ⁻¹' chartSource x.coordinates from
      Set.ext fun _ => mem_csrc]
    exact ((isOpen_discrete _).preimage continuous_block).inter
      ((RegularModel.isOpen (n := ⊤) x.coordinates).preimage continuous_coordinates)
  leftInv x := by
    intro y hy
    have ⟨ht, hn⟩ := mem_csrc.mp hy
    exact BlockPoint.ext ht.symm (RegularModel.leftInv (n := ⊤) x.coordinates hn)
  smoothOn_coord x :=
    (RegularModel.smoothOn_coord x.coordinates).comp smooth_coordinates.smoothOn (fun _ h => (mem_csrc.mp h).2)
  smoothOn_chartInverse x := by
    have h : chartImage x ⊆ chartImage (X := Pants × Pants) x.coordinates := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.coordinates, (mem_csrc.mp hy).2, rfl⟩
    exact (smooth_mk _).comp_smoothOn ((RegularModel.smoothOn_chartInverse x.coordinates).mono h)
  uniqueDiff x y := by
    rw [target]
    exact RegularModel.uniqueDiff (n := ⊤) x.coordinates y.coordinates
  denseInterior x y := by
    rw [target]
    exact RegularModel.denseInterior (n := ⊤) x.coordinates y.coordinates

instance : Boundaryless BlockPoint where
  inside x := by
    rw [Inside, leafTarget, target]
    exact Boundaryless.inside x.coordinates

-- Both maps have exactly the identity in-chart differential by construction.
theorem diff_mk (b : Bool) (x) : diff (mk b) x = 1 :=
  diff_id x

theorem diff_coordinates (z : BlockPoint) : diff coordinates z = 1 :=
  diff_id z

/-! ### Coordinates -/

theorem invLocalDiffeomorphismAt_firstMap (e : Seam) {x : CollarProduct} (hx : |x.1.1| < width) :
    LocalInverseAt ⊤ (firstMap e) (firstGet e) x :=
  (invLocalDiffeomorphismAt_mk e.block _).comp ((Pants.cuff_invLocalDiffeomorphismAt e.cuff hx).prodMap (LocalInverseAt.id (x := x.2)))

theorem localDiffeomorphismAt_firstMap (e : Seam) {x : CollarProduct} (hx : |x.1.1| < width) :
    LocalDiffeomorphismAt ⊤ (firstMap e) x :=
  ⟨_, invLocalDiffeomorphismAt_firstMap e hx⟩

theorem invLocalDiffeomorphismAt_secondMap (e : Seam) {x : CollarProduct} (hx : |x.1.1| < width) :
    LocalInverseAt ⊤ (secondMap e) (secondGet e) x :=
  (invLocalDiffeomorphismAt_mk e.block _).comp
    (LocalInverseAt.swap.comp ((Pants.cuff_invLocalDiffeomorphismAt e.cuff hx).prodMap (LocalInverseAt.id (x := x.2))))

theorem localDiffeomorphismAt_secondMap (e : Seam) {x : CollarProduct} (hx : |x.1.1| < width) :
    LocalDiffeomorphismAt ⊤ (secondMap e) x :=
  ⟨_, invLocalDiffeomorphismAt_secondMap e hx⟩

theorem invLocalDiffeomorphismAt_sectorMap (s : Sector) {x : CornerCoord}
    (hx : x ∈ CornerCoord.box width) :
    LocalInverseAt ⊤ (sectorMap s) (sectorGet s) x :=
  (invLocalDiffeomorphismAt_mk s.edge.block _).comp
    ((Pants.cuff_invLocalDiffeomorphismAt s.edge.cuff hx.1).prodMap (Pants.cuff_invLocalDiffeomorphismAt s.cuff hx.2))

theorem localDiffeomorphismAt_sectorMap (s : Sector) {x : CornerCoord}
    (hx : x ∈ CornerCoord.box width) :
    LocalDiffeomorphismAt ⊤ (sectorMap s) x :=
  ⟨_, invLocalDiffeomorphismAt_sectorMap s hx⟩

theorem diff_firstMap (e : Seam) {x : CollarProduct} (hx : |x.1.1| < width) (v) :
    diff (firstMap e) x v = (diff (Pants.cuff e.cuff) x.1 v.1, v.2) := by
  have h : SmoothAt 1 (Pants.cuff e.cuff) (Prod.fst x) :=
    (Pants.cuff_invLocalDiffeomorphismAt _ hx).smoothAt.of_le le_top
  change diff (fun y => ((Pants.cuff e.cuff ∘ Prod.fst) y, y.2)) x v = _
  rw [diff_prodMk (h.comp smoothAt_fst) smoothAt_snd,
    diff_comp h smoothAt_fst, diff_prod1, diff_prod2]
  rfl

theorem diff_secondMap (e : Seam) {x : CollarProduct} (hx : |x.1.1| < width) (v) :
    diff (secondMap e) x v = (v.2, diff (Pants.cuff e.cuff) x.1 v.1) := by
  have h : SmoothAt 1 (Pants.cuff e.cuff) (Prod.fst x) :=
    (Pants.cuff_invLocalDiffeomorphismAt _ hx).smoothAt.of_le le_top
  change diff (fun y => (y.2, (Pants.cuff e.cuff ∘ Prod.fst) y)) x v = _
  rw [diff_prodMk smoothAt_snd (h.comp smoothAt_fst),
    diff_comp h smoothAt_fst, diff_prod1, diff_prod2]
  rfl

theorem diff_sectorMap (s : Sector) {x : CornerCoord} (hx : x ∈ CornerCoord.box width) (v) :
    diff (sectorMap s) x v =
      (diff (Pants.cuff s.edge.cuff) x.1 v.1, diff (Pants.cuff s.cuff) x.2 v.2) := by
  have h : SmoothAt 1 (Pants.cuff s.edge.cuff) (Prod.fst x) :=
    (Pants.cuff_invLocalDiffeomorphismAt _ hx.1).smoothAt.of_le le_top
  have k : SmoothAt 1 (Pants.cuff s.cuff) (Prod.snd x) :=
    (Pants.cuff_invLocalDiffeomorphismAt _ hx.2).smoothAt.of_le le_top
  change diff (fun y => ((Pants.cuff s.edge.cuff ∘ Prod.fst) y,
    (Pants.cuff s.cuff ∘ Prod.snd) y)) x v = _
  rw [diff_prodMk (h.comp smoothAt_fst) (k.comp smoothAt_snd),
    diff_comp h smoothAt_fst, diff_comp k smoothAt_snd, diff_prod1, diff_prod2]
  rfl

end Yamabe.Surgery.BlockPoint

end

end OAI
