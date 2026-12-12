module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.BasicU
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Basic
public import OAI.NumberTheory.Transcendence.Geo.Topos.PushFiber
public import OAI.NumberTheory.Transcendence.Geo.Topos.ToStalk
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramRG
import OAI.NumberTheory.Transcendence.Geo.TopSite.BaseChange

/-!
# From the point site

We use the one-point space to pass from "U of global pre-log
sections" to sections of sheaf U. This reduces compatibility
and filtration questions to the regular functoriality of U.

* `Pin.site`, `sites`: terminal geometry.
* `Coeffs.pinned`: for coefficients living there, recover the diagram
  of stalks, with `pinFill` going to global sections.
* `PLRingCoeffs.pin`: send coefficients to that geometry by taking
  global sections. `fromPin` is the counit evaluation map.
* Analogous procedure on charts, and induced maps for U.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

namespace Pin

abbrev site := TopSite Unit
abbrev pt : site.pt := ()

lemma center : site.IsCenter pt := TopSite.isCenter_subsingleton pt

def stop (X : Site) : Geom X site := Geom.constPt X pt

lemma stop_apply (X : Site) (x) : stop X x = pt := rfl

lemma stop_comp {X Y : Site} (f : Geom X Y) : (stop Y).comp f = stop X :=
  Geom.constPt_comp ..

abbrev sites (J : Type*) [Category* J] : Sites J where
  obj _ := site
  map _ := .id _
  map_id _ := rfl
  map_comp _ _ := (Geom.id_comp _).symm

variable {J : Type*} [Category* J]

def stops (S : Sites J) : S.Map (sites J) where
  app _ := stop _
  naturality _ := (Geom.id_comp _).trans (stop_comp _).symm

variable (A : CxSh site)

def fill : A.stalk pt ⟶ₖ A.globalCx where
  f i := {
    toFun x := A.mkSection (fun _ _ => x) (by
      obtain ⟨s, rfl⟩ := (A.globalEval_bijective center i).2 x
      exact CxSh.map_sectionEval s)
    map_zero' := CxSh.section_ext (fun _ _ => rfl)
    map_add' _ _ := CxSh.section_ext (fun _ _ => rfl)
  }
  comm _ _ := CxSh.section_ext (fun _ _ => rfl)

lemma eval_fill : (A.globalEval pt).comp (fill A) = .id _ := rfl

lemma fill_linear {R : Type*} [Ring R] [A.Scalar R] : (fill A).Linear R :=
  fun _ _ _ => CxSh.section_ext (fun _ _ => rfl)

lemma fill_nat {A B : CxSh site} (u : A.Arrow B) :
    u.global.comp (fill A) = (fill B).comp (u.app pt) :=
  Cx.Hom.ext (fun _ _ => CxSh.section_ext (fun _ _ => rfl))

lemma fill_into_qiso (ha : A.BoundedBelow) :
    (A.intoRsections.comp (fill A)).Qiso :=
  (A.god.globalEval_qiso center).cancel_left (A.augment_qiso ha pt)

end Pin

variable {J : Type*} [Category* J]

namespace Coeffs

def pinned (A : Coeffs (Pin.sites J)) : Jᵒᵖ ⥤ Cx where
  obj i := (A.obj i.unop).stalk Pin.pt
  map f := (A.map f.unop).app Pin.pt
  map_id _ := by rw [unop_id, A.map_id]; rfl
  map_comp _ _ := by rw [unop_comp, A.map_comp]; rfl

variable {A B C : Coeffs (Pin.sites J)}

def Arrow.pinned (u : A.Arrow B) : Cx.NatX A.pinned B.pinned where
  app i := (u.app i.unop).app Pin.pt
  naturality {i _} f := congrArg (fun g => show (A.obj i.unop).stalk Pin.pt ⟶ₖ _ from g.app Pin.pt)
    (u.naturality f.unop)

lemma Arrow.pinned_comp (u : A.Arrow B) (v : B.Arrow C) :
    (v.comp u).pinned = v.pinned.comp u.pinned := rfl

lemma Arrow.pinned_id (A : Coeffs (Pin.sites J)) :
    (id A).pinned = .id _ := rfl

def pinFill (A : Coeffs (Pin.sites J)) : Cx.NatX A.pinned A.globalCx where
  app i := Pin.fill (A.obj i.unop)
  naturality f := Pin.fill_nat (A.map f.unop)

lemma Arrow.pinFill (u : A.Arrow B) :
    u.global.comp A.pinFill = B.pinFill.comp u.pinned :=
  Cx.NatX.ext fun _ => Pin.fill_nat _

end Coeffs

/-! PL rings -/

namespace PLRingSh

variable {S T U : Site} {A : PLRingSh S} {B : PLRingSh T} {C : PLRingSh U}

abbrev pin (A : PLRingSh S) := const Pin.site A.sections

def fromPin (A : PLRingSh S) : A.pin.Map A (Pin.stop S) :=
  (Chart.sectionsChart A).toMapOver _

def Map.pin {f : Geom T S} (u : A.Map B f) : A.pin.Hom B.pin :=
  Map.const _ u.sections

lemma Map.pin_stalk {f : Geom T S} (u : A.Map B f) :
    u.pin.stalk Pin.pt = u.sections := rfl

abbrev Arrow.pin (u : A.Arrow B) : A.pin.Arrow B.pin := u.toMap.pin.arrow

lemma Arrow.pin_id : (id A).pin = .id _ := rfl

lemma Arrow.pin_comp (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).pin = v.pin.comp u.pin :=
  Arrow.ext (Geom.id_comp _).symm (fun _ => HEq.rfl)

lemma Arrow.fromPin (u : A.Arrow B) :
    u.comp A.fromPin.arrow = B.fromPin.arrow.comp u.pin :=
  Arrow.ext ((Pin.stop_comp _).trans (Geom.id_comp _).symm) (fun _ => HEq.rfl)

def Chart.pin {P : PLRing} (c : Chart P A) : Chart P A.pin :=
  (const Pin.site A.sections).pre c.sections

lemma Chart.pin_stalk {P : PLRing} (c : Chart P A) :
    c.pin.stalk Pin.pt = c.sections := rfl

end PLRingSh

namespace PLRingCoeffs

variable {S T : Sites J} {A : PLRingCoeffs S} {B : PLRingCoeffs T} {f : T.Map S}

@[implicit_reducible]
def pin (A : PLRingCoeffs S) : PLRingCoeffs (Pin.sites J) where
  obj i := (A.obj i).pin
  move g := (A.move g).pin
  move_id i := (congrArg PLRingSh.Arrow.pin (A.move_id i)).trans PLRingSh.Arrow.pin_id
  move_comp g h := (congrArg PLRingSh.Arrow.pin (A.move_comp g h)).trans
    (PLRingSh.Arrow.pin_comp ..)

def fromPin (A : PLRingCoeffs S) : Map (Pin.stops S) A.pin A where
  app i := (A.obj i).fromPin
  naturality g := (A.move g).arrow.fromPin

def Map.pin (u : Map f A B) : A.pin.Hom B.pin where
  app i := (u.app i).pin
  naturality g := (PLRingSh.Arrow.pin_comp ..).symm.trans
    ((congrArg PLRingSh.Arrow.pin (u.naturality g)).trans (PLRingSh.Arrow.pin_comp ..))

lemma Map.fromPin (u : Map f A B) :
    u.arrow.comp A.fromPin.arrow = B.fromPin.arrow.comp u.pin.arrow :=
  Arrow.ext (funext fun i => (u.app i).arrow.fromPin)

namespace Chart
variable {P : PLRing}

def pin (c : Chart P A) : Chart P A.pin where
  app i := (c.app i).pin
  naturality g := congrArg PLRingSh.Chart.pin (c.naturality g)

lemma pin_app (c : Chart P A) (i) : c.pin.app i = (c.app i).pin := rfl

lemma pin_post (c : Chart P A) (u : Map f A B) :
    (c.post u).pin = c.pin.post u.pin := rfl

lemma post_fromPin (c : Chart P A) : c.pin.post A.fromPin = c := rfl

variable {k l : Type*} [CommRing k] [CommRing l]
variable (a : Chart (Prelog.units k).bundle A) (b : Chart (Prelog.units l).bundle B)

abbrev UBfromPin (L : ℕ∞) : TrayCoeffs.Map (Pin.stops S) (a.pin.UB L) (a.UB L) :=
  a.pin.UBmap a le_rfl (.id _) A.fromPin rfl

abbrev UBmapPin {K L : ℕ∞} (hle : L ≤ K) (φ : k →+* l) (p : Map f A B)
    (h : a.post p = b.pre (Prelog.unitsMap φ).bundle) :
    (a.pin.UB K).Hom (b.pin.UB L) :=
  a.pin.UBmap b.pin hle φ p.pin (congrArg Chart.pin h)

lemma UBmap_fromPin {K L : ℕ∞} (hle : L ≤ K) (φ : k →+* l) (p : Map f A B)
    (h : a.post p = b.pre (Prelog.unitsMap φ).bundle) :
    (a.UBmap b hle φ p h).arrow.comp (a.UBfromPin K).arrow =
      (b.UBfromPin L).arrow.comp (a.UBmapPin b hle φ p h).arrow :=
  UBmap_arrow_square rfl p.fromPin

end Chart
end PLRingCoeffs
end OAI.NumberTheory.Transcendence
