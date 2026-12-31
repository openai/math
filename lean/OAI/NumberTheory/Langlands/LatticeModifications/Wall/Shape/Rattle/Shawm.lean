module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Duet
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.TileReg
import OAI.NumberTheory.Langlands.WittVector.Unit
import OAI.NumberTheory.Langlands.AG.Separated

/-!
# The tiled special neighborhood supplies coherent arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}

variable {A : Ordnance S} {B : R.Alg}

namespace Spark

open Exchange _root_.WittVector WittVector

variable (o : r.Spark A) (z : r.Hot) (t : R.Coord B) (e : S.inputs B)

def tile : Tile R.p (R.Coord B) where
  t := o.peg z t
  eg := teichmuller R.p (o.preLead z t e)
  ea := teichmuller R.p (o.postLead z t e)

lemma tile_map {C : R.Alg} (f : B ⟶ C) :
    (o.tile z t e).map (core.map R.p f).hom.toRingHom =
      o.tile z (R.line.map f t) (S.inputs.map f e) := by
  unfold tile
  rw [← map_peg, ← map_preLead, ← map_postLead]
  simp only [Tile.map, map_teichmuller]
  rfl

variable {o}

lemma Valid.tile_γ (h : o.Valid) :
    (o.tile z t e).γ =
      R.p - teichmuller R.p (A.T.nudge A.N 0 t e (r.left z.h)) := by
  rw [← h.preLead_eq, map_mul]
  rfl

lemma Valid.tile_α (h : o.Valid) :
    (o.tile z t e).α =
      R.p - teichmuller R.p (A.T.nudge A.N 0 t e (r.right z.h)) := by
  rw [← h.postLead_eq, map_mul]
  rfl

variable {t e}

lemma Valid.tile_good (h : o.Valid) (k : o.Kindled t e) (reg : IsRegular t) :
    (o.tile z t e).Good where
  reg_t := o.peg_reg z _ reg
  reg_γ := by rw [h.tile_γ]; exact standard_regular _
  reg_α := by rw [h.tile_α]; exact standard_regular _
  unit := by
    rw [isUnit_iff_coeff_zero]
    change IsUnit (constantCoeff ((o.tile z t e).ea - (o.tile z t e).eg))
    rw [map_sub]
    exact k z

lemma Valid.spaced (h : o.Valid) (k : o.Kindled t e) (reg : IsRegular t) :
    r.Spaced (A.T.nudge A.N 0 t e) := by
  intro i a ha
  let z : r.Hot := ⟨i,a,ha⟩
  exact ⟨_,h.tile_good z k reg,h.tile_γ z ..,h.tile_α z ..⟩

end Spark
variable {T : Trait S} {m : ℕ}

structure Ballroom (M : Model (Layer.plain S m) T) : Prop extends Hall M where
  total : PerfectQP (M.space ×ₛ S.inputs)
  stream : IsOpenMap (ptMap (prod.fst : M.space ×ₛ S.inputs ⟶ M.space))
  pipe : Affine (prod.fst : M.space ×ₛ S.inputs ⟶ M.space)

namespace Airlock

variable [ChartedAPI R.k]
variable {M : Model (Layer.plain S m) A.T} (room : Ballroom M)
  {c : r.Airlock A M} {o : r.Spark A}

include room

lemma Good.bed_charted (h : c.Good o) : Charted c.bed := by
  have ht := room.total.charted
  exact ht.pb h.charted ht _ _

lemma Good.coax_charted (h : c.Good o) : Charted c.coax.U :=
  room.valid.charted.pb h.charted room.total.charted _ _

omit [ChartedAPI R.k] in
lemma Good.coax_affine (h : c.Good o) : IsAffine c.coax.U := by
  have he : Affine (zero M ≫ prod.fst ..) :=
    show Affine (𝟙 M.space) from Affine.of_isIso _
  exact ((he.of_comp room.pipe.separated).pb_snd _).isAffine h.affine

lemma Good.reeds (h : c.Good o) (ho : o.Valid) : c.coax.Reeds where
  affine := h.coax_affine room
  blows := (h.broad.base (pb.isPullback (zero M) c.over).flip).blows
    (h.coax_charted room) room.valid.charted
  joins := h.coax_joins
  spaced x reg := by
    have k := h.kindled (c.inlet.app x)
    rw [c.inlet_t,c.inlet_error] at k
    have s := ho.spaced k reg
    erw [Trait.nudge_zero] at s
    exact s

end Airlock

lemma proj_injective_domain (F : R.Alg) [IsDomain F] :
    Function.Injective (core.proj R.p F) := by
  let P := core R.p F
  let j : P ⟶ F := core.proj R.p F
  let S := j.hom.range
  let B := CommAlgCat.of R.k S
  let u : P ⟶ B := CommAlgCat.ofHom j.hom.rangeRestrict
  let v : B ⟶ F := CommAlgCat.ofHom S.val
  have hs : IsDomain B := inferInstanceAs (IsDomain S)
  have := CharP.of_ringHom_of_ne_zero (algebraMap R.k B) R.p (Fact.out (p := R.p.Prime)).ne_zero
  have : PerfectRing B R.p := PerfectRing.ofSurjective _ _ (by
    intro x
    obtain ⟨z,hz⟩ := x.prop
    have : u z = x := Subtype.ext hz
    obtain ⟨w,hw⟩ := (pfrobEquiv P R.p).surjective z
    exact ⟨u w,(map_pow u.hom w R.p).symm.trans ((congrArg u.hom hw).trans this)⟩)
  have e : u ≫ core.lift R.p v = 𝟙 P := core.ext R.p (by
    rw [Category.assoc, core.lift_proj, Category.id_comp]
    rfl)
  have left (x : P) : core.lift R.p v (u x) = x :=
    congrArg (fun g => g.hom x) e
  intro x y h
  have : u x = u y := Subtype.ext h
  rw [← left x,← left y,this]

lemma Coax.Reeds.holds {M : Model (Layer.plain S m) A.T} {c : r.Coax M}
    (hc : c.Reeds) {D : Ordnance r.dst}
    {k : ℕ∞} {le : k ≤ m} (t : c.Tuned D.T k le)
    {n : ℕ} (i : n + (1:ℕ∞) ≤ k) (room : k+2 ≤ m)
    (ex : r.Exact A.N) (mb : r.Match A D) (loose : M.Loose A.N) :
    Arch.Holds (t.arch i) A.N D.N :=
  t.holds i room (fun {F} _ u hz => hc.spaced u (Exchange.reflect_reg
    (core.proj R.p F).hom.toRingHom (proj_injective_domain F) (isRegular_iff_ne_zero.mpr hz)))
    ex mb loose

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
