module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Still
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Adornment
public import OAI.NumberTheory.Langlands.AG.EStamp.Stamp

/-!
# Cells over a model

Map from a Cell to a fixed Model over the plain layer, above the evident
forgetful map. Also pulling the stamp of a Drape along such a map.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {l : ℕ} {O P : Layer S} {M : Model (.plain S l) A.T}

namespace Ordnance.Cell

@[ext]
structure Over (X : A.Cell O) (M : Model (.plain S l) A.T) where
  map : X.M.Map M
  unit : map.layer.e = 1
  equivariant : X.M.act.Equivariant M.act map.map

namespace Over

variable {X : A.Cell O} {Y : A.Cell P} (q : X.Over M)

include q in
lemma le : l ≤ O.level :=
  ENat.natCast_le_natCast.mp q.map.layer.le

lemma layer_eq : q.map.layer = O.forgetPlain q.le :=
  Layer.Map.eq_plain q.unit

lemma unique (h : A.Body) (hm : M.Polarized) (p q : X.Over M) : p = q :=
  Over.ext (h.uniq_rise _ hm (p.layer_eq.trans q.layer_eq.symm))

def trans (a : X.Arrow Y) : Y.Over M where
  map := a.map.trans q.map
  unit := by change a.map.layer.e * q.map.layer.e = 1; rw [a.unit,q.unit,mul_one]
  equivariant := a.equivariant.trans q.equivariant

def phi : X.farm.Map M.farm := q.map.farmMap q.equivariant

lemma phi_trans (a : X.Arrow Y) :
    (q.trans a).phi = a.farmMap.trans q.phi :=
  a.map.farmMap_trans q.map _ _

lemma param {B} (x : X.farm.space B) :
    M.farm.param.val (q.phi.map.app x) = X.farm.param.val x := by
  have h : q.phi.layer.e = 1 := q.unit
  rw [q.phi.param_eq, h, PNat.one_coe, pow_one]

lemma base {B} (x : X.farm.space B) :
    (M.map.app (q.phi.map.app x)).2 =
      (S.forget q.map.layer.le).app (O.base.app (X.M.map.app x)) := by
  change ((q.map.map ≫ M.map).app x).2 = _
  rw [q.map.over]
  exact q.map.layer.base _

end Over

lemma exists_over (h : A.Body) (ho : A.Holds O) (hl : l ≤ O.level)
    (hp : M.Polarized) (hu : M.Loose A.N) :
    ∃ X : A.Cell O, Nonempty (X.Over M) := by
  obtain ⟨X,p,hp,he⟩ := h.rise (O.forgetPlain hl) _ rfl ho hp hu
  exact ⟨X,⟨p,(congrArg _ hp).trans rfl,he⟩⟩

end Ordnance.Cell

lemma pull_stamp_congr {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
    {f g : X ⟶ Y} {a : GD.Map G H f} {b : GD.Map G H g} (e : EStamp H)
    (h : f = g) (ha : a.arr = b.arr) : e.pull a = e.pull b := by
  subst g
  cases a; cases b; cases ha; rfl

lemma Farm.Map.pull_stamp_sp {M : Farm O} {N : Farm P} (a : M.Map N)
    (e : EStamp N.gd) :
    (e.pull a.gdMap).pull M.gdSp = (e.pull N.gdSp).pull a.special.gdMap :=
  pull_stamp_congr (a := M.gdSp.trans a.gdMap) (b := a.special.gdMap.trans N.gdSp)
    e a.comm.symm a.comm_arr.symm

namespace Drape

variable (D : Drape M) {X : A.Cell O} (q : X.Over M)

def total : EStamp X.farm.gd := D.e.pull q.phi.gdMap

lemma total_vertical : (D.total q).Vertical X.farm.param :=
  EStamp.Vertical.pull _ D.vertical q.phi.away

lemma total_trans {Y : A.Cell P} (a : X.Arrow Y) :
    D.total (q.trans a) = (D.total q).pull a.farmMap.gdMap := by rw [total,q.phi_trans]; rfl

lemma total_sp :
    (D.total q).pull X.farm.gdSp = (D.e.pull M.gdSp).pull q.map.special.gdMap :=
  q.phi.pull_stamp_sp _

end Drape

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
