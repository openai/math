module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.KiteBlink
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LayoutGeo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Drain
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.Wing.Plume

/-! # Air and stage geometry -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space QC Wing
variable {R : Roster} {S : Shape R} {T : Trait S} {n : ℕ+} {l : ℕ}
    {ι : Type} [Finite ι]

private lemma aff_core {X : Space R.k} (h : IsAffine X) :
    IsAffine (X.onCore R.p) := by
  have := h.isIso_corePerfection R.p
  exact (h.perfection R.p).of_iso (asIso (X.corePerfection R.p)).symm

lemma Kite.air_affine (T : Trait S) (l : ℕ) :
    IsAffine (air T l).arr :=
  .of_pullback (Reframe.mask_isPullback l _)
    (aff_core (S.court_affine l))
    (.of_pullback (prod.isPullback ..) R.toGround.isAffine_line (S.atlas_affine l) .pt)
    (aff_core S.inputsOrd_affine)

private lemma plain_sp_base (S : Shape R) (l : ℕ) : IsIso (Layer.plain S l).spBase := by
  apply (Space.isIso_iff_bijective _).mpr
  intro A
  constructor
  · rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨z,t⟩,hz⟩ e
    exact Subtype.ext (Prod.ext (hx.trans hz.symm) e)
  · exact fun x => ⟨⟨((0 : R.Coord A),x),rfl⟩,rfl⟩

variable [ChartedAPI R.k]
private lemma portable {X : Space R.k} (h : PerfectQP X) : Zariski X ∧ PerfectLocal R.p X :=
  have := h.qcSepScheme
  have := h.charted.isPerfect R.p
  ⟨inferInstance,inferInstance⟩


variable [CourtyardAPI R.k]

lemma Lug.Adornment.port {Z : Lug S l} (h : Z.Adornment) :
    (Zariski Z.space ∧ PerfectLocal R.p Z.space) ∧
    Zariski Z.gd.arr ∧ PerfectLocal R.p Z.gd.arr :=
  have hx := h.proper.rep.domain (S.atlas_pqp l)
  ⟨portable hx,portable ((Reframe.src_pqpRep l _).domain hx)⟩

omit [ChartedAPI R.k] in
lemma Model.Valid.sp_pqp {M : Model (Layer.plain S l) T} (h : M.Valid) :
    PerfectQP M.special.space :=
  have := plain_sp_base S l
  h.proper.rep (pb.isPullback ..)
     (.of_iso (asIso (Layer.plain S l).spBase) (S.atlas_pqp l))

lemma Model.Valid.sp_light {M : Model (Layer.plain S l) T} (h : M.Valid) :
    IsOpenMap (ptMap M.special.gd.src) ∧ Reduced M.special.space ∧ Reduced M.special.gd.arr :=
  have x := h.sp_pqp.charted
  have y := M.special.act.fresh.toAiry.arr x
  ⟨y.2,x.reduced,y.1.reduced⟩

omit [Finite ι] [CourtyardAPI R.k] [ChartedAPI R.k] in
lemma Kite.Cargo.anchored {K : Kite S ι l} (u : K.Cargo T n) :
    Zariski u.hinge.C ∧ PerfectLocal R.p u.hinge.C := by
  change Zariski (K.base.C.perfection R.p) ∧ PerfectLocal R.p (K.base.C.perfection R.p)
  have := (S.table_affine l).scheme
  have := K.base.closed_c.affine.representable.scheme
  exact ⟨inferInstance,inferInstance⟩


omit [Finite ι] in
lemma Kite.Cargo.cover_e {K : Kite S ι l} (u : K.Cargo T n) : u.e.Cover := by
  have e := u.M.act.fresh.toAiry.arr u.polarized.charted
  have d : Dense u.e.ideal.good := by rw [u.ideal]; exact u.blowup.dense
  exact ⟨e.1,d.preimage e.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
