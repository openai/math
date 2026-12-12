module

public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Pairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramPairing

/-!
# Cup pairing on CDGA coefficients

`CDGACoeffs.cup`, `one`, `cup_DGA`, `cup_flip`, `ConstMap.cup_bilinear`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CDGACoeffs

open CategoryTheory

variable {J I : Type*} [Category* J] [Category* I]
variable {S : Sites J} {T : Sites J}
variable {A : CDGACoeffs S} {A' : CDGACoeffs S} {B : CDGACoeffs T} {f : T.Map S}
variable {R : Type*} [CommRing R]

def cup (A : CDGACoeffs S) : A.cx.Pairing A.cx A.cx where
  app p := (A.obj p).cup
  naturality g := (A.move g).cup

def one (A : CDGACoeffs S) (i) : (A.cx.obj i).globalCx.E 0 := (A.obj i).one

lemma cup_app (p) : A.cup.app p = (A.obj p).cup := rfl

lemma one_apply (i) : A.one i = (A.obj i).one := rfl

lemma move_one {i j} (g : i ⟶ j) :
    (A.cx.map g).global.f 0 (A.one j) = A.one i :=
  (A.move g).cx_one
lemma cup_DGA (A : CDGACoeffs S) : A.cup.DGA A.one := fun p => (A.obj p).cup_DGA

lemma cup_flip (A : CDGACoeffs S) : A.cup.flip = A.cup :=
  Coeffs.Pairing.ext <| funext fun p => (A.obj p).cup_flip

lemma Arrow.cup (u : A.Arrow B) : A.cup.MapsArrow B.cup u.cx u.cx u.cx :=
  fun p => (u.app p).cup

lemma Map.cup (u : Map f A B) : A.cup.MapsArrow B.cup u.cx u.cx u.cx :=
  u.arrow.cup

lemma Map.cupHom (u : A.Hom A') : A.cup.Maps A'.cup u.cxHom u.cxHom u.cxHom :=
  fun p => (u.app p).cupHom

lemma Arrow.cx_one (u : A.Arrow B) (i) : (u.cx.app i).global.f 0 (A.one i) = B.one i :=
  (u.app i).cx_one

lemma Map.cx_one (u : Map f A B) (i) : (u.cx.app i).global.f 0 (A.one i) = B.one i :=
  u.arrow.cx_one i

lemma ConstMap.single_cup (c : A.ConstMap R) :
    (Coeffs.Pairing.const S (Cx.single.mul R)).Maps A.cup c.single c.single c.single :=
  fun p => (c.app p).single_cup

lemma ConstMap.cup_bilinear (c : A.ConstMap R) :
    letI := c.scalar
    A.cup.Bilinear R :=
  fun p => (c.app p).cup_bilinear

lemma unit_cup (A : CDGACoeffs S) :
    (Coeffs.Pairing.const S (Cx.single.mul ℤ)).Maps A.cup A.unit A.unit A.unit :=
  (ConstMap.int A).single_cup

lemma cxOfConst_cup (S : Sites J) (D : CDGA) :
    (Coeffs.Pairing.const S D.cup).Maps (const S D).cup
      (cxOfConst S D) (cxOfConst S D) (cxOfConst S D) :=
  fun _ => CDGASh.cxOfConst_cup _ D

lemma cxToConst_cup (S : Sites J) (D : CDGA) :
    (const S D).cup.Maps (.const S D.cup)
      (cxToConst S D) (cxToConst S D) (cxToConst S D) :=
  fun _ => CDGASh.cxToConst_cup _ D

lemma reindex_cup (A : CDGACoeffs S) (F : I ⥤ J) :
    (A.reindex F).cup = A.cup.whisker F := rfl

end OAI.NumberTheory.Transcendence.CDGACoeffs
