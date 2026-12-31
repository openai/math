module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Param
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flex
public import OAI.NumberTheory.Langlands.AG.Parameter.ZarNear.Portico
public import OAI.NumberTheory.Langlands.AG.GD.Roof
public import OAI.NumberTheory.Langlands.AG.GD.FF

/-!
# Partial comparison over a common parameter

Use a "roof near the special fibre" (Portico) for maps involving local
choices of frames. The choices must be possible Zariski-locally near
parameter zero. This gives a roof between special fibres.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} {S S' : Shape R} {O : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {U : Space R.k}

/-- Partial roof between models, over the same parameter. -/
@[ext] structure Portico (M : Model O T) (N : Model O' T') (src : U ⟶ M.space) where
  tgt : U ⟶ N.space
  base {A} (u : U A) :
    N.flexBase.app (tgt.app u) = M.flexBase.app (src.app u)
  map : GD.Map (M.gd.restrict src) N.gd tgt
  cover : M.param.ZarNear src

/-- Partial roof to a layer. -/
abbrev Arch (M : Model O T) (O' : Layer S') (T' : Trait S') (src : U ⟶ M.space) :=
  Portico M (show Model O' T' from Stage.trivial (O'.reframe T')) src

namespace Model

abbrev port (M : Model O T) (src : U ⟶ M.space) : Space R.k :=
  pb M.spIncl src

abbrev gate (M : Model O T) (src : U ⟶ M.space) : M.port src ⟶ M.special.space :=
  pb.fst _ _

abbrev foyer (M : Model O T) (src : U ⟶ M.space) : GD (M.port src) :=
  M.special.gd.restrict (M.gate src)

/-- Groupoid map from special choices to total choices. -/
def embark (M : Model O T) (src : U ⟶ M.space) :
    GD.Map (M.foyer src) (M.gd.restrict src) (pb.snd ..) :=
  ((M.special.gd.restrictMap _).trans M.gdSp).lift _ (pb.condition ..).symm

lemma foyer_zero (M : Model O T) {A} (x : M.special.space A) :
    M.flexBase.app (M.spIncl.app x) = (0 : R.Coord A) := by
  change O.t.app (M.map.app x.val.1) = _
  rw [x.2]
  exact x.val.2.2

lemma foyer_injective (M : Model O T) {A} :
    Function.Injective (M.spIncl.app (A := A)) := by
  rintro x y h
  refine Subtype.ext (Prod.ext h (Subtype.ext ?_))
  exact x.2.symm.trans ((congrArg M.map.app h).trans y.2)

lemma foyer_ff (M : Model O T) : M.gdSp.FF := by
  intro A x y a h
  let b : M.special.gd.arr A := ⟨x,a.actor,by
    rw [← M.equivariant_spIncl.inputs, ← h.src]; exact a.fits⟩
  have hb : M.gdSp.arr.app b = a := Reframe.Arrow.ext h.src.symm (Shape.Actor.lower_refl _)
  refine ⟨b, ⟨⟨rfl, M.foyer_injective ?_⟩, hb⟩, ?_⟩
  · rw [← M.gdSp.tgt, hb]
    exact h.tgt
  · rintro c ⟨hc,t⟩
    exact Reframe.Arrow.ext hc.src
      ((Shape.Actor.lower_refl _).symm.trans (congrArg Reframe.Arrow.actor t))

end Model

namespace Portico

variable {M : Model O T} {N : Model O' T'} {src : U ⟶ M.space} (P : Portico M N src)

lemma gate_surj (_P : Portico M N src) : ZarSurj (M.gate src) :=
  _P.cover.special _ M.param_sp

def sp : M.port src ⟶ N.special.space where
  app x := ⟨(P.tgt.app x.val.2, ⟨N.map.app (P.tgt.app x.val.2), by
    change N.flexBase.app _ = _
    rw [P.base, ← x.2, M.foyer_zero]⟩), rfl⟩
  naturality _ _ := N.foyer_injective (by
    erw [N.spIncl.naturality]
    exact P.tgt.naturality ..)

lemma sp_comm : P.sp ≫ N.spIncl = pb.snd .. ≫ P.tgt := rfl

lemma exists_spMap : ∃ a : GD.Map (M.foyer src) N.special.gd P.sp,
    a.arr ≫ N.gdSp.arr = (M.embark src).arr ≫ P.map.arr :=
  N.foyer_ff.exists_lift ((M.embark src).trans P.map) P.sp P.sp_comm

def spMap : GD.Map (M.foyer src) N.special.gd P.sp := P.exists_spMap.choose

lemma spMap_comm :
    P.spMap.arr ≫ N.gdSp.arr = (M.embark src).arr ≫ P.map.arr :=
  P.exists_spMap.choose_spec

lemma sp_actor {A} (a : (M.foyer src).arr A) :
    (P.spMap.arr.app a).actor =
    (P.map.arr.app ((M.embark src).arr.app a)).actor :=
  (Shape.Actor.lower_refl _).symm.trans
    (congrArg (fun f : _ ⟶ N.gd.arr => (f.app a).actor) P.spMap_comm)

/-- Roof induced on special fibres. -/
def roof : GD.Roof M.special.gd N.special.gd :=
  ⟨_, _, _, P.gate_surj.fpqc, P.spMap⟩

def top : M.port src ⟶ O'.sp := P.sp ≫ N.special.map

def topMap : GD.Map (M.foyer src) O'.spAct.gd P.top :=
  P.spMap.trans N.special.gdMap

lemma top_actor {A} (a : (M.foyer src).arr A) :
    (P.topMap.arr.app a).actor =
    (P.map.arr.app ((M.embark src).arr.app a)).actor :=
  (Shape.Actor.lower_refl _).trans (P.sp_actor a)

lemma top_eq {A} (x : M.port src A) :
    (P.top.app x).val = N.map.app (P.tgt.app x.val.2) := rfl

end Portico

namespace Arch

lemma top_val {M : Model O T} {src : U ⟶ M.space} (P : Arch M O' T' src)
    {A} (x : M.port src A) : (P.top.app x).val = P.tgt.app x.val.2 := rfl

end Arch

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
