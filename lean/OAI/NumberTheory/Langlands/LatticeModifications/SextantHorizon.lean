module

public import OAI.NumberTheory.Langlands.LatticeModifications.SextantScale
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-!
# Endpoint bundles for a polygon
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

open scoped Pointwise
namespace Polygon

section
variable (p k) (b : Polygon w)

/-- Normalized path. -/
def orbit (v : b.Vertex) : chain p k w ⟶ lat p k n :=
  chain.vertex p k w (b.vertex v).val ≫
    pi.π _ b.factor ≫ lat.shrink p k n (-b.power v)

/-- Terminal vertex, divided one further time so it coincides with the first on the tile. -/
def wake : chain p k w ⟶ lat p k n :=
  b.orbit p k (Fin.last _) ≫ lat.shrink p k n (-1)

abbrev dawn := lat.film (b.orbit p k 0)

abbrev dusk := lat.film (b.wake p k)
end

lemma orbit_app (b : Polygon w) (x : chain p k w A) (v) :
    (b.orbit p k v).app x =
      shrinkBy (-b.power v) (x.v (b.vertex v).val b.factor) := rfl

lemma orbit_tile (a : Mosaic w) {b} (hb : b ∈ a.blocks) (x : a.tile p k A) :
    (b.orbit p k 0).app x.val = (a.tileBase p k).app x b.factor := by
  rw [orbit_app,x.2 _ _ (a.boundary_start hb),power_zero,← shrinkBy_add,
    neg_add_cancel,shrinkBy_zero]
  rfl

lemma wake_tile (a : Mosaic w) {b} (hb : b ∈ a.blocks) (x : a.tile p k A) :
    (b.wake p k).app x.val = (a.tileBase p k).app x b.factor := by
  rw [wake,comp_app,lat.shrink_app,orbit_app,x.2 _ _ (a.boundary_end hb),b.power_last a hb,
    ← shrinkBy_add,← shrinkBy_add,show ∀ i : ℤ, -1 + -(i - 1) + i = 0 from by omega,
    shrinkBy_zero]
  rfl

variable [PerfectRing A p] (b : Polygon w)

abbrev arcLat (x : chain p k w A) (v : b.Vertex) :=
  lat.lattice ((b.orbit p k v).app x)

lemma orbit_normPath (x : Chain p w A) :
    (fun v => (b.arcLat x.pt v).sub) = b.normPath (Lat.inverts_p ..) x.placements := by
  funext v
  let L := x.v (b.vertex v).val b.factor
  change _ = (Lat.inverts_p ..).shift (-b.power v) L.sub
  unfold arcLat
  rw [Lat.shift_sub,orbit_app]
  exact congrArg Lat.sub (lat.lattice_eq (Lat.shrinkHom_pt.shrink _ L)).symm

lemma orbit_down (x : chain p k w A) :
    DownPath (p : WittVector p A) WittVector.constantCoeff b.wt
      (fun v => (b.arcLat x v).sub) := by
  obtain ⟨x,rfl⟩ := Chain.pt_bijective.2 x
  rw [orbit_normPath]
  exact x.follows.normPath (leg_p ..) _ b

lemma wake_last (x : chain p k w A) :
    (b.arcLat x (Fin.last _)).sub =
      (p : WittVector p A) • (lat.lattice ((b.wake p k).app x)).sub := by
  rw [← (Lat.inverts_p ..).shift_one,Lat.shift_sub]
  refine congrArg Lat.sub (lat.lattice_eq ?_).symm
  rw [Lat.shrinkHom_pt.shrink,lat.pt_lattice,wake,comp_app,lat.shrink_app,← shrinkBy_add,
    add_neg_cancel,shrinkBy_zero]

variable (p k)

lemma reaches : lat.Lands 1 (b.wake p k) (b.orbit p k 0) := by
  intro C _ x v hv
  rw [Lat.scale_one]
  apply (b.orbit_down x).anti (Fin.zero_le (Fin.last _))
  change _ ∈ (b.arcLat x _).sub
  rw [wake_last]
  exact ⟨v,hv,rfl⟩

variable [Finite E]

/-- The endpoint residue test. -/
def horizon : b.dusk p k ⟶ b.dawn p k := (b.reaches p k).slide

variable {p k}

lemma horizon_residue {x : chain p k w A} {L M : Lat p n A}
    (hx : L.pt = (b.wake p k).app x) (hy : M.pt = (b.orbit p k 0).app x)
    (v : L.sub) (u : M.sub) (e : u.val = (p : WittVector p A) • v.val) :
    (b.horizon p k).app x (lat.residue hx v) = lat.residue hy u :=
  (b.reaches p k).slide_residue hx hy v u (by rw [e,Lat.scale_one])

end Polygon

lemma lat.residue_zero_iff [PerfectRing A p] {x : lat p k n A} {L : Lat p n A}
    (h : L.pt = x) (v : L.sub) :
    residue h v = 0 ↔ v.val ∈ (p : WittVector p A) • L.sub := by
  obtain rfl := lattice_eq h
  rw [← (Lat.inverts_p ..).shift_one,Lat.shift_sub]
  exact (universal p k n).residue_ker x v

variable [PerfectRing A p] [Finite E]

lemma Polygon.horizon_zero (b : Polygon w) (x : chain p k w A) :
    (b.horizon p k).app x = 0 ↔
      (b.arcLat x (Fin.last _)).sub ≤ (p : WittVector p A) • (b.arcLat x 0).sub := by
  have hx := lat.pt_lattice ((b.wake p k).app x)
  have hy := lat.pt_lattice ((b.orbit p k 0).app x)
  have u := (b.orbit_down x).anti (Fin.zero_le (Fin.last _))
  constructor
  · intro h z hz
    have z0 := u hz
    apply (lat.residue_zero_iff hy ⟨z,z0⟩).mp
    rw [b.wake_last] at hz
    obtain ⟨v,hv,e⟩ := hz
    rw [← b.horizon_residue hx hy ⟨v,hv⟩ _ e.symm,h]
    rfl
  · intro h
    ext t
    obtain ⟨v,rfl⟩ := lat.residue_surj hx t
    have hz : (p : WittVector p A) • v.val ∈ (b.arcLat x (Fin.last _)).sub := by
      rw [b.wake_last]
      exact ⟨v,v.2,rfl⟩
    exact (b.horizon_residue hx hy v ⟨_,u hz⟩ rfl).trans ((lat.residue_zero_iff hy _).mpr (h hz))

lemma Mosaic.hits_horizon (a : Mosaic w) (x : chain p k w A) :
    a.Hits x ↔ ∀ b : a.Block, (b.val.horizon p k).app x = 0 := by
  obtain ⟨x,rfl⟩ := Chain.pt_bijective.2 x
  rw [hits_pt,Centered,returns_iff_le (leg_p ..) x.follows,Subtype.forall]
  apply forall_congr' fun b => forall_congr' fun _ => ?_
  rw [← b.orbit_normPath,b.horizon_zero]

end OAI.NumberTheory.Langlands.LatticeModifications
