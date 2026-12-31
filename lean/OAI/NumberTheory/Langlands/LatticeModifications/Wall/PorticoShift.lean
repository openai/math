module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine

/-!
# Precomposing Porticos
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} {S S' : Shape R} {O : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {U : Space R.k}

namespace Portico

variable {M : Model O T} {N : Model O' T'} {src : U ⟶ M.space}
  {L : Layer S} {X : Model L T} {V : Space R.k} {v : V ⟶ X.space}

/-- Passing to another source model and cover. -/
structure Shift (X : Model L T) (v : V ⟶ X.space)
    (M : Model O T) (src : U ⟶ M.space) where
  map : X.Map M
  unit : map.layer.e = 1
  equivariant : X.act.Equivariant M.act map.map
  via : V ⟶ U
  comm : via ≫ src = v ≫ map.map
  cover : X.param.ZarNear v

set_option backward.isDefEq.respectTransparency.types false in
lemma shift_base (m : X.Map M) (hm : m.layer.e = 1)
    {A} (x : X.space A) :
    M.flexBase.app (m.map.app x) = X.flexBase.app x := by
  change O.t.app ((m.map ≫ M.map).app x) = _
  rw [m.over, comp_app, m.layer.t, hm, Ground.ram_one]
  rfl

/-- The pullback cover. -/
def shiftPB (src : U ⟶ M.space) (hs : M.param.ZarNear src)
    (m : X.Map M) (hm : m.layer.e = 1)
    (he : X.act.Equivariant M.act m.map) :
    Shift X (pb.fst m.map src) M src :=
  ⟨m, hm, he, pb.snd .., (pb.condition ..).symm, hs.base _ _ (fun x =>
    congrArg (core.proj R.p _) (shift_base m hm x))⟩

namespace Shift

variable (σ : Shift X v M src)

/-- Induced map on choices. -/
def total : GD.Map (X.gd.restrict v) (M.gd.restrict src) σ.via :=
  ((X.gd.restrictMap _).trans σ.equivariant.map).lift _ σ.comm

def sp : X.port v ⟶ M.port src :=
  pb.lift (X.gate v ≫ σ.map.special.map) (pb.snd .. ≫ σ.via) (by
    rw [Category.assoc, Category.assoc, σ.comm, σ.map.comm,
      ←Category.assoc, ←Category.assoc]
    unfold Model.gate
    rw [pb.condition])

def spMap : GD.Map (X.foyer v) (M.foyer src) σ.sp :=
  ((X.special.gd.restrictMap _).trans σ.map.special.equivariant.map).lift _ rfl

lemma gate_comm : σ.sp ≫ M.gate src = X.gate v ≫ σ.map.special.map := rfl

lemma sp_comm : σ.sp ≫ pb.snd .. = pb.snd .. ≫ σ.via := rfl

lemma embark_comm :
    σ.spMap.arr ≫ (M.embark src).arr = (X.embark v).arr ≫ σ.total.arr := by
  ext A a : 1
  exact GD.Restrict.Arrow.ext rfl rfl (Reframe.Arrow.ext
    (congrArg (fun f : _ ⟶ M.space => f.app a.val.src) σ.map.comm)
    ((Shape.Actor.lower_refl _).trans (congrArg (Shape.Actor.lower σ.equivariant.le)
      (Shape.Actor.lower_refl a.val.actor).symm)))

end Shift

variable (P : Portico M N src) (σ : Shift X v M src)

def pre : Portico X N v :=
  ⟨σ.via ≫ P.tgt, fun x => by
    rw [comp_app, P.base]
    change M.flexBase.app ((σ.via ≫ src).app x) = _
    rw [σ.comm, comp_app, shift_base _ σ.unit],
    σ.total.trans P.map, σ.cover⟩

lemma pre_sp : (P.pre σ).sp = σ.sp ≫ P.sp := rfl

lemma pre_spMap :
    (P.pre σ).spMap.arr = σ.spMap.arr ≫ P.spMap.arr := by
  have e : (P.pre σ).spMap.arr ≫ N.gdSp.arr = σ.spMap.arr ≫ (P.spMap.arr ≫ N.gdSp.arr) := by
    rw [spMap_comm, spMap_comm, ←Category.assoc σ.spMap.arr, σ.embark_comm]
    rfl
  ext A a : 1
  let G := X.foyer v
  have ha : G.Edge a (G.src.app a) (G.tgt.app a) := ⟨rfl,rfl⟩
  apply N.foyer_ff.inj (ha.push _) (ha.push (σ.spMap.trans P.spMap))
  exact congrArg (fun f : _ ⟶ N.gd.arr => f.app a) e

lemma pre_top : (P.pre σ).top = σ.sp ≫ P.top := rfl

lemma pre_topMap :
    (P.pre σ).topMap.arr = σ.spMap.arr ≫ P.topMap.arr := by
  change (P.pre σ).spMap.arr ≫ _ = _
  rw [pre_spMap]
  rfl

end Portico

/-- Precomposition with inferred return type an Arch. -/
abbrev Arch.preArch {M : Model O T} {src : U ⟶ M.space}
    {L : Layer S} {X : Model L T} {V : Space R.k} {v : V ⟶ X.space}
    (P : Arch M O' T' src) (σ : Portico.Shift X v M src) :
    Arch X O' T' v := P.pre σ

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
