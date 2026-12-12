module

public import OAI.NumberTheory.Transcendence.Geo.Topos.SemiPairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.StepPairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.Rpush

/-!
# Cup products

For `P : CxSh.Pairing X Y Z`:

* `P.god` pairing of Godement resolutions;
* `P.onCochains U`, `P.rg`: cup products;
* `P.Rpush f`: higher direct image pairing.

Supports all maps/squares and strict associativity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh.Pairing

variable {R : Site} {S : Site} {T : Site}
variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S}
variable {X' : CxSh S} {Y' : CxSh S} {Z' : CxSh S}
variable {A : CxSh T} {B : CxSh T} {C : CxSh T}
variable {K : Type*} [Ring K]
variable {U : Sh S} {V : Sh T}

variable (P : Pairing X Y Z)

def cosimp : Semi.Product X.cosimp Y.cosimp Z.cosimp where
  app := P.step
  comm := P.maps_coface

lemma cosimp_app (n : ℕ) : P.cosimp.app n = P.step n := rfl

lemma flip_cosimp : P.flip.cosimp = P.cosimp.flip :=
  Semi.Product.ext (funext P.flip_step)

def god : Pairing X.god Y.god Z.god :=
  P.cosimp.tot

def onCochains (U : Sh S) : Cx.Pairing (X.cochains U) (Y.cochains U) (Z.cochains U) :=
  P.god.onSection U

abbrev rg : Cx.Pairing X.Rsections Y.Rsections Z.Rsections :=
  P.onCochains (Sh.const S Unit)

def Rpush (f : Geom S T) : Pairing (f.Rpush X) (f.Rpush Y) (f.Rpush Z) :=
  P.god.push f

lemma maps_godProj (p : S.pt) :
    (P.god.app p).Maps (P.cosimp.stalk p).tot
      (X.godProj p) (Y.godProj p) (Z.godProj p) :=
  P.cosimp.maps_proj p

lemma maps_cochainUnpack (U : Sh S) :
    (P.onCochains U).Maps (P.cosimp.sec U).tot
      (X.cochainUnpack U) (Y.cochainUnpack U) (Z.cochainUnpack U) :=
  P.cosimp.maps_unpack U

lemma maps_augment : P.Maps P.god X.augment Y.augment Z.augment :=
  P.cosimp.maps_aug P X.isAug_coact Y.isAug_coact Z.isAug_coact P.maps_coact

lemma maps_intoCochains (U : Sh S) :
    (P.onSection U).Maps (P.onCochains U)
      (X.intoCochains U) (Y.intoCochains U) (Z.intoCochains U) :=
  P.maps_augment.onSection U

lemma maps_intoRsections :
    P.global.Maps P.rg X.intoRsections Y.intoRsections Z.intoRsections :=
  P.maps_intoCochains _

lemma maps_res_onCochains {U' : Sh S} (k : U'.Hom U) :
    (P.onCochains U).Maps (P.onCochains U') (X.god.res k) (Y.god.res k) (Z.god.res k) :=
  P.god.maps_res k

variable (f : Geom S T)

lemma maps_pushToR :
    (P.push f).Maps (P.Rpush f) (f.pushToR X) (f.pushToR Y) (f.pushToR Z) :=
  P.maps_augment.push f

lemma maps_Rcounit :
    (P.Rpush f).MapsArrow P.god (f.Rcounit X) (f.Rcounit Y) (f.Rcounit Z) :=
  P.god.maps_counit f

lemma maps_globalToPush :
    P.global.Maps (P.push f).global (f.globalToPush X) (f.globalToPush Y) (f.globalToPush Z) := by
  apply (P.maps_pushGlobalCx f).reflect (fun i => (f.pushGlobalCx_bijective _ i).1)
  rw [Geom.pushGlobal_toPush, Geom.pushGlobal_toPush, Geom.pushGlobal_toPush]
  exact fun _ _ _ _ _ _ => rfl

lemma maps_sectionsPush (U : Sh T) :
    (P.onSection (f.pullSh U)).Maps ((P.push f).onSection U)
      (f.sectionsPush X U) (f.sectionsPush Y U) (f.sectionsPush Z U) := by
  intro i j k h x y
  apply (f.pushSection_bijective _ U _).1
  rw [P.maps_pushSection f U, Geom.pushSection_sectionsPush, Geom.pushSection_sectionsPush,
    Geom.pushSection_sectionsPush]

lemma maps_leray :
    P.rg.Maps (P.Rpush f).rg (f.leray X) (f.leray Y) (f.leray Z) :=
  (P.Rpush f).maps_intoRsections.comp (P.god.maps_globalToPush f)

lemma maps_lerayOn (U : Sh T) :
    (P.onCochains (f.pullSh U)).Maps ((P.Rpush f).onCochains U)
      (f.lerayOn X U) (f.lerayOn Y U) (f.lerayOn Z U) :=
  ((P.Rpush f).maps_intoCochains U).comp (P.god.maps_sectionsPush f U)

lemma MapsArrow.adjoint {P} {Q : Pairing A B C} {a : A.Arrow X} {b : B.Arrow Y} {c : C.Arrow Z}
    (m : Q.MapsArrow P a b c) (h : c.base = f) :
    Q.Maps (P.push f) (f.adjoint a (m.left.trans h)) (f.adjoint b (m.right.trans h))
      (f.adjoint c h) := by
  rw [← mapsArrow_arrow]
  refine mapsArrow_of_counit f rfl rfl ?_
  rw [Geom.counit_adjoint, Geom.counit_adjoint, Geom.counit_adjoint]
  exact m

lemma MapsArrow.Radjoint {P} {Q : Pairing A B C} {a : A.Arrow X} {b : B.Arrow Y} {c : C.Arrow Z}
    (m : Q.MapsArrow P a b c) (h : c.base = f) :
    Q.Maps (P.Rpush f) (f.Radjoint a (m.left.trans h)) (f.Radjoint b (m.right.trans h))
      (f.Radjoint c h) :=
  (P.maps_pushToR f).comp (m.adjoint f h)

variable (g : Geom T R)

lemma maps_mid :
    (P.push (g.comp f)).MapsArrow (P.push f) (f.mid g X) (f.mid g Y) (f.mid g Z) :=
  (P.maps_counit (g.comp f)).intoPush f g rfl

lemma maps_composePush :
    (P.push (g.comp f)).Maps ((P.push f).push g)
      (f.composePush g X) (f.composePush g Y) (f.composePush g Z) :=
  (P.maps_mid f g).adjoint g rfl

lemma maps_composeR :
    (P.Rpush (g.comp f)).Maps ((P.Rpush f).Rpush g)
      (f.composeR g X) (f.composeR g Y) (f.composeR g Z) :=
  (P.god.maps_mid f g).Radjoint g rfl

variable {P}

namespace MapsArrow
variable {Q : Pairing A B C} {a : X.Arrow A} {b : Y.Arrow B} {c : Z.Arrow C}

lemma cosimp (m : P.MapsArrow Q a b c) :
    P.cosimp.MapsArrow Q.cosimp a.cosimp b.cosimp c.cosimp :=
  m.step

lemma god (m : P.MapsArrow Q a b c) :
    P.god.MapsArrow Q.god a.god b.god c.god :=
  m.cosimp.tot

lemma onCochains (m : P.MapsArrow Q a b c) (k : Sh.Piece c.base U V) :
    (P.onCochains U).Maps (Q.onCochains V)
      (a.onCochains (k.rebase m.left.symm))
      (b.onCochains (k.rebase m.right.symm)) (c.onCochains k) :=
  m.god.onSection k

lemma rg (m : P.MapsArrow Q a b c) : P.rg.Maps Q.rg a.rg b.rg c.rg :=
  m.god.global

lemma Rpush (m : P.MapsArrow Q a b c)
    {R' : Site} (f : Geom S R) (g : Geom T R') (i : Geom R' R)
    (h : i.comp g = f.comp c.base) :
    (P.Rpush f).MapsArrow (Q.Rpush g)
      (a.Rpush f g i (by rw [m.left]; exact h)) (b.Rpush f g i (by rw [m.right]; exact h))
      (c.Rpush f g i h) :=
  m.god.push f g i h

end MapsArrow

namespace Maps
variable {Q : Pairing X' Y' Z'} {a : X.Hom X'} {b : Y.Hom Y'} {c : Z.Hom Z'}

lemma cosimp (m : P.Maps Q a b c) :
    P.cosimp.Maps Q.cosimp a.cosimp b.cosimp c.cosimp :=
  m.step

lemma god (m : P.Maps Q a b c) :
    P.god.Maps Q.god a.god b.god c.god :=
  m.cosimp.tot

lemma onCochains (m : P.Maps Q a b c) (U : Sh S) :
    (P.onCochains U).Maps (Q.onCochains U) (a.onCochains U) (b.onCochains U) (c.onCochains U) :=
  m.god.onSection U

lemma rg (m : P.Maps Q a b c) :
    P.rg.Maps Q.rg a.rg b.rg c.rg :=
  m.onCochains _

lemma Rpush (m : P.Maps Q a b c) :
    (P.Rpush f).Maps (Q.Rpush f) (a.Rpush f) (b.Rpush f) (c.Rpush f) :=
  m.god.push f

end Maps

namespace Assoc
variable {Q : Pairing Z X' Z'} {P' : Pairing Y X' Y'} {Q' : Pairing X Y' Z'}

lemma cosimp (m : P.Assoc Q P' Q') :
    P.cosimp.Assoc Q.cosimp P'.cosimp Q'.cosimp :=
  m.step

lemma god (m : P.Assoc Q P' Q') :
    P.god.Assoc Q.god P'.god Q'.god :=
  m.cosimp.tot

lemma onCochains (m : P.Assoc Q P' Q') (U : Sh S) :
    (P.onCochains U).Assoc (Q.onCochains U) (P'.onCochains U) (Q'.onCochains U) :=
  m.god.onSection U

lemma rg (m : P.Assoc Q P' Q') :
    P.rg.Assoc Q.rg P'.rg Q'.rg :=
  m.onCochains _

lemma Rpush (m : P.Assoc Q P' Q') :
    (P.Rpush f).Assoc (Q.Rpush f) (P'.Rpush f) (Q'.Rpush f) :=
  m.god.push f

end Assoc

namespace LeftLinear
variable [Z.Scalar K] [X.Scalar K]

lemma cosimp (m : P.LeftLinear K) :
    P.cosimp.LeftLinear K :=
  m.step

lemma god (m : P.LeftLinear K) :
    P.god.LeftLinear K :=
  m.cosimp.tot

lemma onCochains (m : P.LeftLinear K) (U : Sh S) :
    (P.onCochains U).LeftLinear K :=
  m.god.onSection U

lemma rg (m : P.LeftLinear K) :
    P.rg.LeftLinear K :=
  m.onCochains _

lemma Rpush (m : P.LeftLinear K) :
    (P.Rpush f).LeftLinear K :=
  m.god.push f

end LeftLinear

namespace RightLinear
variable [Z.Scalar K] [Y.Scalar K]

lemma cosimp (m : P.RightLinear K) :
    P.cosimp.RightLinear K :=
  m.step

lemma god (m : P.RightLinear K) :
    P.god.RightLinear K :=
  m.cosimp.tot

lemma onCochains (m : P.RightLinear K) (U : Sh S) :
    (P.onCochains U).RightLinear K :=
  m.god.onSection U

lemma rg (m : P.RightLinear K) :
    P.rg.RightLinear K :=
  m.onCochains _

lemma Rpush (m : P.RightLinear K) :
    (P.Rpush f).RightLinear K :=
  m.god.push f

end RightLinear

namespace Bilinear
variable [Z.Scalar K] [X.Scalar K] [Y.Scalar K]

lemma cosimp (m : P.Bilinear K) :
    P.cosimp.Bilinear K :=
  m.step

lemma god (m : P.Bilinear K) :
    P.god.Bilinear K :=
  m.cosimp.tot

lemma onCochains (m : P.Bilinear K) (U : Sh S) :
    (P.onCochains U).Bilinear K :=
  m.god.onSection U

lemma rg (m : P.Bilinear K) :
    P.rg.Bilinear K :=
  m.onCochains _

lemma Rpush (m : P.Bilinear K) :
    (P.Rpush f).Bilinear K :=
  m.god.push f

end Bilinear

end OAI.NumberTheory.Transcendence.CxSh.Pairing
