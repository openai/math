module

public import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Topos.Continuity

/-!
# Global sections to stalks of direct images

`f.pushToStalk A p` is global sections of A to the stalk at p of `f.pushCx A`.
`f.toStalk A p` is the derived version, Rsections to stalk of `f.Rpush A`.
At a center (all neighborhoods have pointed section), both maps are
degreewise bijective.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

variable {X : Site} {Y : Site} {X' : Site} {Y' : Site}
variable {A : CxSh X} {B : CxSh X'}
variable {K : Type*} [Ring K]

/-- Every neighborhood of p has a pointed section. -/
def Site.IsCenter (X : Site) (p : X.pt) : Prop :=
  ∀ U, Surjective (fun s : (X.chart U).Sections => s p ())

lemma Site.IsCenter.bijective {p : X.pt} (h : X.IsCenter p)
    {F : X.pt → Type*} (a : Sheets F) :
    Bijective (fun s : a.Sections => s p ()) := by
  constructor
  · intro s t e
    obtain ⟨U, x, _⟩ := a.exists_good (s p ())
    obtain ⟨V, y, _, _, w⟩ := a.local_eq (s.isGlobal U) (t.isGlobal U) x e
    obtain ⟨z, _⟩ := h V y
    ext q
    exact w q (z q ())
  · intro v
    obtain ⟨U, x, t, ht, rfl⟩ := a.exists_good v
    obtain ⟨s, rfl⟩ := h U x
    exact ⟨⟨_, ht.map.comp s.map⟩, rfl⟩

namespace CxSh

/-- Same as `gEval` (in TopSite.Acyclic); local spelling to avoid the import. -/
abbrev globalEval (A : CxSh X) (p : X.pt) : A.globalCx ⟶ₖ A.stalk p :=
  A.sectionEval _ p ()

lemma globalEval_linear (A : CxSh X) [A.Scalar K] (p : X.pt) :
    (A.globalEval p).Linear K :=
  A.sectionEval_linear (Sh.const _ Unit) p ()

lemma Arrow.globalEval (u : A.Arrow B) (q : X'.pt) :
    (B.globalEval q).comp u.global =
      (u.app q).comp (A.globalEval (u.base q)) := rfl

lemma globalEval_bijective (A : CxSh X) {p : X.pt} (h : X.IsCenter p) (i) :
    Bijective ((A.globalEval p).f i) :=
  h.bijective (A.sheets i)

lemma globalEval_qiso (A : CxSh X) {p : X.pt} (h : X.IsCenter p) :
    (A.globalEval p).Qiso :=
  Cx.Hom.qiso_of_bijective _ (A.globalEval_bijective h)

end CxSh

attribute [local irreducible] CxSh.Arrow.rg CxSh.Hom.rg

namespace Geom

variable (f : Geom X Y) (A : CxSh X)

def pushToStalk (p : Y.pt) : A.globalCx ⟶ₖ (f.pushCx A).stalk p :=
  ((f.pushCx A).globalEval p).comp (f.globalToPush A)

def toStalk (p : Y.pt) : A.Rsections ⟶ₖ (f.Rpush A).stalk p :=
  f.pushToStalk A.god p

lemma pushToStalk_linear [A.Scalar K] (p : Y.pt) :
    (f.pushToStalk A p).Linear K :=
  ((f.pushCx A).globalEval_linear p).comp (f.linear_globalToPush A)

lemma toStalk_linear [A.Scalar K] (p : Y.pt) :
    (f.toStalk A p).Linear K :=
  f.pushToStalk_linear A.god p

lemma pushToStalk_bijective {p : Y.pt} (h : Y.IsCenter p) (i) :
    Bijective ((f.pushToStalk A p).f i) :=
  ((f.pushCx A).globalEval_bijective h i).comp
    (bijective_iff_has_inverse.mpr ⟨(f.pushGlobalCx A).f i,
      fun x => Cx.Hom.congr_f (f.pushGlobal_toPush A) x,
      fun x => Cx.Hom.congr_f (f.globalToPush_push A) x⟩)

lemma toStalk_bijective {p : Y.pt} (h : Y.IsCenter p) (i) :
    Bijective ((f.toStalk A p).f i) :=
  f.pushToStalk_bijective A.god h i

lemma pushToStalk_qiso {p : Y.pt} (h : Y.IsCenter p) :
    (f.pushToStalk A p).Qiso :=
  Cx.Hom.qiso_of_bijective _ (f.pushToStalk_bijective A h)

lemma toStalk_qiso {p : Y.pt} (h : Y.IsCenter p) :
    (f.toStalk A p).Qiso :=
  f.pushToStalk_qiso A.god h

lemma pushToStalk_counit (p : Y.pt) :
    (f.pushToStalk A p).comp (f.counitCx A).global =
      (f.pushCx A).globalEval p := by
  rw [pushToStalk, Cx.Hom.comp_assoc]
  rw [show (f.counitCx A).global = f.pushGlobalCx A from rfl,
    globalToPush_push, Cx.Hom.comp_id]

lemma counit_pushToStalk (x : X.pt) :
    ((f.counitCx A).app x).comp (f.pushToStalk A (f x)) = A.globalEval x := by
  unfold pushToStalk
  change (_ : _ ⟶ₖ _).comp (((f.pushCx A).globalEval ((f.counitCx A).base x)).comp _) = _
  rw [← Cx.Hom.comp_assoc, ← CxSh.Arrow.globalEval, Cx.Hom.comp_assoc,
    show (f.counitCx A).global = f.pushGlobalCx A from rfl,
    pushGlobal_toPush, Cx.Hom.comp_id]

lemma Rcounit_toStalk (x : X.pt) :
    ((f.Rcounit A).app x).comp (f.toStalk A (f x)) = A.god.globalEval x :=
  f.counit_pushToStalk A.god x

lemma globalEval_leray (p : Y.pt) :
    ((f.Rpush A).god.globalEval p).comp (f.leray A) =
      ((f.Rpush A).augment.app p).comp (f.toStalk A p) := rfl

end Geom

variable {j : Geom X' X} {g : Geom X' Y'} {f : Geom X Y} {i : Geom Y' Y}

namespace CxSh.Arrow

lemma pushToStalk (u : A.Arrow B) (h : i.comp g = f.comp u.base) (p : Y'.pt) :
    ((u.push _ _ _ h).app p).comp (f.pushToStalk A (i p)) =
      (g.pushToStalk B p).comp u.global := by
  unfold Geom.pushToStalk
  rw [Cx.Hom.comp_assoc, ← u.globalToPush h]
  rfl

lemma toStalk (u : A.Arrow B) (h : i.comp g = f.comp u.base) (p : Y'.pt) :
    ((u.Rpush _ _ _ h).app p).comp (f.toStalk A (i p)) =
      (g.toStalk B p).comp u.rg := by
  rw [rg]; exact u.god.pushToStalk h p

lemma pushToStalkAt (u : A.Arrow B) (h : i.comp g = f.comp u.base)
    {p : Y'.pt} {q : Y.pt} (e : i p = q) :
    ((u.push _ _ _ h).appAt e).comp (f.pushToStalk A q) =
      (g.pushToStalk B p).comp u.global := by
  subst q; exact u.pushToStalk h p

lemma toStalkAt (u : A.Arrow B) (h : i.comp g = f.comp u.base)
    {p : Y'.pt} {q : Y.pt} (e : i p = q) :
    ((u.Rpush _ _ _ h).appAt e).comp (f.toStalk A q) =
      (g.toStalk B p).comp u.rg := by
  subst q; exact u.toStalk h p

lemma qiso_Rpush_app_iff (u : A.Arrow B) (h : i.comp g = f.comp u.base)
    {p : Y'.pt} (hp : Y'.IsCenter p) (hq : Y.IsCenter (i p)) :
    ((u.Rpush _ _ _ h).app p).Qiso ↔ u.rg.Qiso := by
  have l := f.toStalk_qiso A hq
  have r := g.toStalk_qiso B hp
  exact ⟨fun s => r.cancel_left (u.toStalk h p ▸ s.comp l),
    fun s => l.cancel_right (by rw [toStalk]; exact r.comp s)⟩

end CxSh.Arrow

lemma Geom.qiso_bcArrow_app_iff (h : i.comp g = f.comp j)
    {p : Y'.pt} (hp : Y'.IsCenter p) (hq : Y.IsCenter (i p)) :
    ((bcArrow h A).app p).Qiso ↔ j.Compare A :=
  (j.pullCxArrow A).qiso_Rpush_app_iff h hp hq

lemma Geom.BaseChange.compare {h : i.comp g = f.comp j} (bc : BaseChange h A)
    {p : Y'.pt} (hp : Y'.IsCenter p) (hq : Y.IsCenter (i p)) :
    j.Compare A :=
  (qiso_bcArrow_app_iff h hp hq).mp (bc p)

namespace CxSh.Hom

variable {C : CxSh X}

lemma pushToStalk (u : A.Hom C) (f : Geom X Y) (p : Y.pt) :
    ((u.push f).app p).comp (f.pushToStalk A p) =
      (f.pushToStalk C p).comp u.arrow.global := by
  rw [← u.arrow.pushToStalk ((Geom.id_comp f).trans (Geom.comp_id f).symm)]
  exact congrArg (fun v => (CxSh.Arrow.app v p).comp (f.pushToStalk A _)) (u.arrow_push f)

lemma toStalk (u : A.Hom C) (f : Geom X Y) (p : Y.pt) :
    ((u.Rpush f).app p).comp (f.toStalk A p) =
      (f.toStalk C p).comp u.rg := by
  rw [← rg_arrow, ← u.arrow.toStalk ((Geom.id_comp f).trans (Geom.comp_id f).symm)]
  exact congrArg (fun v => (CxSh.Arrow.app v p).comp (f.toStalk A _)) (u.arrow_Rpush f)

end CxSh.Hom

lemma Geom.pushToR_pushToStalk (f : Geom X Y) (A : CxSh X) (p : Y.pt) :
    ((f.pushToR A).app p).comp (f.pushToStalk A p) =
      (f.toStalk A p).comp A.intoRsections :=
  A.augment.pushToStalk f p

end OAI.NumberTheory.Transcendence
