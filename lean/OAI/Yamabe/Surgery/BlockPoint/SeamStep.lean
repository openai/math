module
public import OAI.Yamabe.Surgery.BlockPoint.SeamStepData
public import OAI.Yamabe.Surgery.BlockPoint.BasicInstances
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure
import OAI.Yamabe.Surgery.ProductGeometry.ShearGeometry
import OAI.Yamabe.Surgery.Pants.Geometry
import OAI.Yamabe.Surgery.Seam.Rotation
import OAI.Yamabe.Manifolds.TorusDifferential
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.AtlasLocalCharts

namespace OAI

/-!
# Smooth seam transitions and their affine corner germ

Near a gluing face (normal momentum p = 0), verify that the ambient gluing
formulas give mutually inverse diffeomorphism germs, using shear identities and cuff
geometry of the pants. Restriction to the face preserves its strata.

Near a corner, the transverse collar shear has affine Hamiltonian, and the
rotation corrections of the pants symmetry are simply constant translations.
Consequently the gluing formula in corner coordinates is locally affine
(`Sector.turn`). We do not need a single neighborhood size in this result.
-/

namespace Yamabe.Surgery.BlockPoint
open Yamabe.Manifolds
open Set Filter Topology
open Yamabe.Surgery.ProductGeometry
open Yamabe.Surgery.Klein (width)
open Yamabe.Surgery.Seam (rotLo)

/-! The shear hypotheses follow from hyperbolic Fermi charts.
No global choice of lift of alpha is required. -/

private theorem darboux : Shear.Darboux Pants.area := by
  intro y
  obtain ⟨f, x, hx, h⟩ := Pants.exists_fermiChart y
  exact ⟨f, x, hx, h.self_of_nhds.la, h.mono fun _ hz => hz.area_eq⟩

private theorem doubleAngle (e : Seam) (z : UnitAddCircle) :
    (-e.sign) • ((-e.sign) • z) = z := by
  rcases e.sign_cases with h | h <;> simp [h]

private theorem mirror_mirror (e : Seam) (x : Cyl) :
    mirror e (mirror e x) = x := by
  simp only [mirror, neg_neg, doubleAngle, Prod.mk.eta]

private theorem negFst {n : ℕ∞} (x : Cyl) :
    SmoothAt n (fun y => -y.1) x := smoothAt_fst.neg

private theorem ang {n : ℕ∞} (e : Seam) (x : Cyl) :
    SmoothAt n (fun y => (-e.sign) • y.2) x := SmoothWithin.zsmul_circle smoothAt_snd _

private theorem width_zero {p : ℝ} (h : p = 0) : |p| < width := by
  rw [h]
  norm_num [width]

public theorem invLocalDiffeomorphismAt_shear_pants (e : Seam) {x : CollarProduct} (hx : x.1.1 = 0) :
    LocalInverseAt ⊤ (shear Pants.area e.alpha) (shear Pants.area (-e.alpha)) x :=
  invLA_shear darboux e.smooth_alpha hx

public theorem invLocalDiffeomorphismAt_mirror (e : Seam) (x : Cyl) :
    LocalInverseAt ⊤ (mirror e) (mirror e) x := by
  have h (z : Cyl) : SmoothAt ⊤ (mirror e) z := (negFst z).prodMk (ang e z)
  exact ⟨h _, h _, .of_forall (mirror_mirror e), .of_forall (mirror_mirror e)⟩

public theorem diff_mirror (e : Seam) (x : Cyl) (v : ℝ × ℝ) :
    diff (mirror e) x v = (-v.1, -(e.sign : ℝ) * v.2) := by
  have d : diff (fun y => -y.1) x = -diff Prod.fst x :=
    diffWithin_eq (uniqueDiffOnLeaves_univ x (by trivial))
      (show SmoothWithin 1 Prod.fst univ x from smoothWithin_fst).hasFDerivWithinAt_inChart.neg
  unfold mirror
  rw [diff_prodMk (negFst x) (ang e x), d, diff_prod1, ContinuousLinearMap.prod_apply]
  have hz := diffWithin_zsmul_circle_apply (mem_univ x) uniqueDiffOnLeaves_univ smoothWithin_snd (-e.sign) v
  rw [diffWithin_prod2 (mem_univ x) uniqueDiffOnLeaves_univ, zsmul_eq_mul, Int.cast_neg] at hz
  exact Prod.ext rfl hz

public theorem invLocalDiffeomorphismAt_seamFlip (e : Seam) (x : CollarProduct) :
    LocalInverseAt ⊤ (seamFlip e) (seamFlipInv e) x :=
  (invLocalDiffeomorphismAt_mirror e x.1).prodMap (e.invLocalDiffeomorphismAt_iso _)

public theorem seam_fst (e : Seam) (x : CollarProduct) : (seam e x).1.1 = -x.1.1 := rfl

public theorem seamInv_fst (e : Seam) (x : CollarProduct) : (seamInv e x).1.1 = -x.1.1 := rfl

public theorem invLocalDiffeomorphismAt_seam (e : Seam) {x : CollarProduct} (hx : x.1.1 = 0) :
    LocalInverseAt ⊤ (seam e) (seamInv e) x := by
  let y := shear Pants.area e.alpha x
  let z := seamFlip e y
  exact ((LocalInverseAt.id (x := z.1)).prodMap (e.invLocalDiffeomorphismAt_rot z.2)).comp
    (f := seamFlip e ∘ shear Pants.area e.alpha) (x := x)
    ((invLocalDiffeomorphismAt_seamFlip e y).comp (f := shear Pants.area e.alpha) (x := x)
      (invLocalDiffeomorphismAt_shear_pants e hx))

public theorem seam_zero (e : Seam) (z : UnitAddCircle) (x : Pants) :
    seam e ((0, z), x) =
      ((0, (-e.sign) • (z + e.alpha x)), e.rot (e.iso x)) := by
  simp only [seam_eq, Function.comp_apply, shear_zero, seamFlip, Prod.map_apply, mirror,
    neg_zero, id_eq]

public theorem invLocalDiffeomorphismAt_seamInv (e : Seam) {x : CollarProduct} (hx : x.1.1 = 0) :
    LocalInverseAt ⊤ (seamInv e) (seam e) x := by
  obtain ⟨⟨p, z⟩, w⟩ := x
  change p = 0 at hx
  subst p
  let v := e.isoInv (e.rotInv w)
  have h : seam e ((0, (-e.sign) • z - e.alpha v), v) = ((0, z), w) := by
    rw [seam_zero, sub_add_cancel, doubleAngle]
    simp only [v, e.iso_isoInv, e.rot_rotInv]
  rw [← h]
  exact (invLocalDiffeomorphismAt_seam e rfl).symm

private theorem depth (e : Seam) {x : CollarProduct} (hx : x.1.1 = 0) :
    (seam e x).2.boundary = x.2.boundary := by
  obtain ⟨⟨p, z⟩, w⟩ := x
  change p = 0 at hx
  subst p
  simp only [seam_zero, e.boundary_rot, e.boundary_iso]

private theorem depthInv (e : Seam) {x : CollarProduct} (hx : x.1.1 = 0) :
    (seamInv e x).2.boundary = x.2.boundary := by
  have h : (seamInv e x).1.1 = 0 := by rw [seamInv_fst, hx, neg_zero]
  rw [← depth e h, (invLocalDiffeomorphismAt_seamInv e hx).eq]

/-! On the face (normal momentum zero), depth preservation gives
preservation of the corresponding core and single strata. -/

public theorem seam_mem_core (e : Seam) {x : CollarProduct} (hx : x.1.1 = 0) :
    (seam e x).2 ∈ Pants.core ↔ x.2 ∈ Pants.core := by
  rw [Pants.core_boundary, Pants.core_boundary, depth e hx]

public theorem seam_mem_interior (e : Seam) {x : CollarProduct} (hx : x.1.1 = 0) :
    (seam e x).2 ∈ interior Pants.core ↔ x.2 ∈ interior Pants.core := by
  rw [Pants.interior_boundary, Pants.interior_boundary, depth e hx]

public theorem seamInv_mem_core (e : Seam) {x : CollarProduct} (hx : x.1.1 = 0) :
    (seamInv e x).2 ∈ Pants.core ↔ x.2 ∈ Pants.core := by
  rw [Pants.core_boundary, Pants.core_boundary, depthInv e hx]

public theorem seamInv_mem_interior (e : Seam) {x : CollarProduct} (hx : x.1.1 = 0) :
    (seamInv e x).2 ∈ interior Pants.core ↔ x.2 ∈ interior Pants.core := by
  rw [Pants.interior_boundary, Pants.interior_boundary, depthInv e hx]

public theorem step_firstMap (e : Seam) {x : CollarProduct} (hx : |x.1.1| < width) :
    step e (firstMap e x) = secondMap e.dst (seam e x) := by
  simp only [step, Function.comp_apply, (invLocalDiffeomorphismAt_firstMap e hx).eq]

public theorem stepInv_secondMap (e : Seam) {x : CollarProduct} (hx : |x.1.1| < width) :
    stepInv e (secondMap e.dst x) = firstMap e (seamInv e x) := by
  simp only [stepInv, Function.comp_apply, (invLocalDiffeomorphismAt_secondMap e.dst hx).eq]

public theorem invLocalDiffeomorphismAt_step {e : Seam} {x : BlockPoint} (hx : x ∈ firstFace e) :
    LocalInverseAt ⊤ (step e) (stepInv e) x := by
  obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hx
  have h := invLocalDiffeomorphismAt_firstMap e (width_zero hz)
  have hw : |(seam e z).1.1| < width :=
    width_zero (by rw [seam_fst, hz, neg_zero])
  have k := (invLocalDiffeomorphismAt_secondMap e.dst hw).comp (invLocalDiffeomorphismAt_seam e hz)
  rw [← h.eq] at k
  exact k.comp h.symm

public theorem invLocalDiffeomorphismAt_stepInv {e : Seam} {x : BlockPoint}
    (hx : x ∈ secondFace e.dst) :
    LocalInverseAt ⊤ (stepInv e) (step e) x := by
  obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hx
  have h := invLocalDiffeomorphismAt_secondMap e.dst (width_zero hz)
  have hw : |(seamInv e z).1.1| < width :=
    width_zero (by rw [seamInv_fst, hz, neg_zero])
  have k := (invLocalDiffeomorphismAt_firstMap e hw).comp (invLocalDiffeomorphismAt_seamInv e hz)
  rw [← h.eq] at k
  exact k.comp h.symm

public theorem mapsTo_step (e : Seam) : MapsTo (step e) (firstFace e) (secondFace e.dst) := by
  rintro _ ⟨x, ⟨hx, hy⟩, rfl⟩
  rw [step_firstMap e (width_zero hx)]
  exact secondMap_mem_secondFace _
    (by rw [seam_fst, hx, neg_zero]) ((seam_mem_core e hx).mpr hy)

public theorem mapsTo_stepInv (e : Seam) : MapsTo (stepInv e) (secondFace e.dst) (firstFace e) := by
  rintro _ ⟨x, ⟨hx, hy⟩, rfl⟩
  rw [stepInv_secondMap e (width_zero hx)]
  exact firstMap_mem_firstFace _
    (by rw [seamInv_fst, hx, neg_zero]) ((seamInv_mem_core e hx).mpr hy)

public theorem mapsTo_step_single (e : Seam) : MapsTo (step e) (firstSingle e)
    (secondSingle e.dst) := by
  rintro _ ⟨x, ⟨hx, hy⟩, rfl⟩
  rw [step_firstMap e (width_zero hx)]
  exact secondMap_mem_secondSingle _
    (by rw [seam_fst, hx, neg_zero]) ((seam_mem_interior e hx).mpr hy)

public theorem mapsTo_stepInv_single (e : Seam) : MapsTo (stepInv e) (secondSingle e.dst)
    (firstSingle e) := by
  rintro _ ⟨x, ⟨hx, hy⟩, rfl⟩
  rw [stepInv_secondMap e (width_zero hx)]
  exact firstMap_mem_firstSingle _
    (by rw [seamInv_fst, hx, neg_zero]) ((seamInv_mem_interior e hx).mpr hy)

/-! ### The corner germ

Apply the shear-collar formula and thin-collar rotation identity.
A cuff shift only occurs with negative sign, so the minus-sign
factor from mirroring passes unchanged through that shift. -/

private theorem lo_width : rotLo < width := by norm_num [rotLo, width]

private theorem shift (e : Seam) (i : Fin 3) (a b : UnitAddCircle) :
    (-e.sign) • (a + (b + (e.shift i : UnitAddCircle))) =
      (-e.sign) • (a + b) + (e.shift i : UnitAddCircle) := by
  rw [← add_assoc, smul_add, ← AddCircle.coe_zsmul, zsmul_eq_mul,
    Int.cast_neg, e.sign_shift]

private theorem shear_germ (e : Seam) (i : Fin 3) {x : CornerCoord}
    (hp : x.1.1 = 0) (hq : |x.2.1| < width) :
    ∀ᶠ y in 𝓝 x, shear Pants.area e.alpha (y.1, Pants.cuff i y.2) =
      ((y.1.1, y.1.2 + (e.twist i • y.2.2 + (e.shift i : UnitAddCircle))),
        Pants.cuff i (y.2.1 - (e.twist i : ℝ) * y.1.1, y.2.2)) := by
  have hn : ∀ᶠ z in 𝓝 x.2, |z.1| < width :=
    (isOpen_lt continuous_fst.abs continuous_const).mem_nhds hq
  exact shear_collar darboux e.smooth_alpha _ _ _ hp (Pants.cuff_invLocalDiffeomorphismAt i hq).localDiffeomorphismAt
    (hn.mono fun _ hz => Pants.area_cuff i hz)
    (hn.mono fun _ hz => e.alpha_cuff i hz)

public theorem step_sectorMap (s : Sector) {x : CornerCoord}
    (hp : x.1.1 = 0) (hq : |x.2.1| < rotLo) :
    ∀ᶠ y in 𝓝 x, step s.edge (sectorMap s y) = sectorMap s.next (s.turn y) := by
  have hn : ∀ᶠ y in 𝓝 x,
      |y.2.1 - (s.edge.twist s.cuff : ℝ) * y.1.1| < rotLo :=
    (isOpen_lt
      (continuous_snd.fst.sub (continuous_const.mul continuous_fst.fst)).abs
      continuous_const).mem_nhds (by simpa [hp] using hq)
  have hw : ∀ᶠ y in 𝓝 x, |y.1.1| < width :=
    (isOpen_lt continuous_fst.fst.abs continuous_const).mem_nhds (width_zero hp)
  filter_upwards [shear_germ s.edge s.cuff hp (hq.trans lo_width), hn, hw] with y hs hny hwy
  change step s.edge (firstMap s.edge (y.1, Pants.cuff s.cuff y.2)) = _
  rw [step_firstMap s.edge hwy, seam_eq, Function.comp_apply, Function.comp_apply, hs]
  simp only [seamFlip, mirror, Prod.map_apply, id_eq]
  rw [shift, s.edge.rot_iso_cuff s.cuff]
  · rfl
  · exact (abs_lt.mp (hny.trans lo_width)).1
  · exact (abs_lt.mp hny).2.le

end Yamabe.Surgery.BlockPoint

end OAI
