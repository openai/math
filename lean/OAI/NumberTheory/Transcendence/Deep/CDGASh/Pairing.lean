module

public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx
public import OAI.NumberTheory.Transcendence.Geo.Topos.Pairing

/-!
# Cup pairing on sheaves of CDGAs

`CDGASh.cup`, `one`, `cup_DGA`, `cup_flip`, `ConstMap.cup_bilinear`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CDGASh

variable {S : Site} {T : Site}
variable {A : CDGASh S} {A' : CDGASh S} {B : CDGASh T} {f : Geom T S}
variable {R : Type*} [CommRing R]

def cup (A : CDGASh S) : A.cx.Pairing A.cx A.cx where
  app p := (A.stalk p).cup
  map _ _ _ _ hx hy := (A.map_piece_val _ hx).mul (A.map_piece_val _ hy)

def one (A : CDGASh S) : A.cx.globalCx.E 0 :=
  Sheets.mkGlobal _ (fun p => (1 : (A.stalk p).deg0)) fun _ => A.sheets.good_one _

lemma cup_app (p) : A.cup.app p = (A.stalk p).cup := rfl

lemma sectionEval_one (p) :
    (A.cx.sectionEval (Sh.const S Unit) p ()).f 0 A.one = (1 : (A.stalk p).deg0) := rfl

lemma cup_DGA (A : CDGASh S) : A.cup.DGA A.one := fun p => (A.stalk p).cup_DGA

lemma cup_flip (A : CDGASh S) : A.cup.flip = A.cup :=
  CxSh.Pairing.ext fun p => (A.stalk p).cup_flip

lemma Arrow.cup (u : A.Arrow B) : A.cup.MapsArrow B.cup u.cx u.cx u.cx :=
  ⟨rfl, rfl, fun p => (u.app p).cup⟩

lemma Map.cup (u : Map f A B) : A.cup.MapsArrow B.cup u.cx u.cx u.cx :=
  u.arrow.cup

lemma Map.cupHom (u : A.Hom A') : A.cup.Maps A'.cup u.cxHom u.cxHom u.cxHom :=
  fun p => (u.app p).cup

lemma Arrow.cx_one (u : A.Arrow B) : u.cx.global.f 0 A.one = B.one :=
  CxSh.section_ext fun p _ => (u.app p).cx_one

lemma Map.cx_one (u : Map f A B) : u.cx.global.f 0 A.one = B.one :=
  u.arrow.cx_one

lemma ConstMap.single_cup (c : A.ConstMap R) :
    (CxSh.Pairing.const S (Cx.single.mul R)).Maps A.cup c.single c.single c.single :=
  fun p => CDGA.singleMap_cup (c.app p)

lemma ConstMap.single_app_one (c : A.ConstMap R) (p) :
    (c.single.app p).f 0 (Cx.single.mk 0 (1 : R)) = (1 : (A.stalk p).deg0) :=
  congrArg Subtype.val (map_one (c.app p))

lemma ConstMap.cup_bilinear (c : A.ConstMap R) :
    letI := c.scalar
    A.cup.Bilinear R :=
  fun p => (A.stalk p).cup_bilinear (c.app p)

lemma unit_cup (A : CDGASh S) :
    (CxSh.Pairing.const S (Cx.single.mul ℤ)).Maps A.cup A.unit A.unit A.unit :=
  (ConstMap.int A).single_cup

lemma unit_app_one (p) :
    (A.unit.app p).f 0 (Cx.single.mk 0 (1 : ℤ)) = (1 : (A.stalk p).deg0) :=
  (ConstMap.int A).single_app_one p

lemma cxOfConst_cup (S : Site) (D : CDGA) :
    (CxSh.Pairing.const S D.cup).Maps (const S D).cup
      (cxOfConst S D) (cxOfConst S D) (cxOfConst S D) :=
  fun _ _ _ _ _ _ _ => rfl

lemma cxToConst_cup (S : Site) (D : CDGA) :
    (const S D).cup.Maps (.const S D.cup)
      (cxToConst S D) (cxToConst S D) (cxToConst S D) :=
  fun _ _ _ _ _ _ _ => rfl

end OAI.NumberTheory.Transcendence.CDGASh
