module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Rpush
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact

/-!
# Exactness of derived pushforward

* Stalk API for ordinary push (also computes Rpush).
* Section and stalk criteria for exactness properties.
* Rpush preserves quasi-isomorphisms, low quasi-isomorphisms, lower
  bounds and short exact sequences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site}
variable {A : CxSh S} {B : CxSh S} {C : CxSh S}

namespace Geom

open CategoryTheory

variable (f : Geom S T) (A)

lemma pushGermCx (q : T.pt) :
    Site.IsCxGerm (f.pushPre A) (fun U (x : T.ptOver U q) => f.pushCxGerm A x) :=
  fun i => {
    comm := fun j y s => f.pushCxGerm_res A j y i s
    surj := f.pushCxGerm_surj A i
    zero := by
      intro U x s w
      obtain ⟨V,y,j,e,d⟩ := (f.pushCxGerm_eq A x i s 0).mp (w.trans (map_zero _).symm)
      exact ⟨V,y,j,e,d.trans (map_zero _)⟩ }

variable {q : T.pt} {U V : T.Obj}

lemma pushCxGerm_H_surj (i : ℤ) (a : ((f.pushCx A).stalk q).H i) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (A.sectionCx (f.overSh U)).H i),
      (f.pushCxGerm A x).H i s = a :=
  ((f.pushGermCx A q).H i).surj a

lemma pushCxGerm_H_eq (x : T.ptOver U q) (i s t) :
    (f.pushCxGerm A x).H i s = (f.pushCxGerm A x).H i t ↔
      ∃ (V : T.Obj) (y : T.ptOver V q) (j : V ⟶ U), T.map j q y = x ∧
        (A.res (f.overHom j)).H i s = (A.res (f.overHom j)).H i t :=
  ((f.pushGermCx A q).H i).eq_iff x s t

lemma pushCxGerm_res_H (j : V ⟶ U) (y : T.ptOver V q) (i s) :
    (f.pushCxGerm A y).H i ((A.res (f.overHom j)).H i s) =
      (f.pushCxGerm A (T.map j q y)).H i s :=
  ((f.pushGermCx A q).H i).comm j y s

lemma sectionsPush_bijective (U : Sh T) (i) :
    Function.Bijective ((f.sectionsPush A U).f i) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨_, f.pushSection_sectionsPush A U i, f.sectionsPush_pushSection A U i⟩

lemma globalToPush_bijective (i) :
    Function.Bijective ((f.globalToPush A).f i) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨(f.pushGlobalCx A).f i, Cx.Hom.congr_f (f.pushGlobal_toPush A), Cx.Hom.congr_f (f.globalToPush_push A)⟩

lemma pushSection_qiso (U : Sh T) : (f.pushSection A U).Qiso :=
  (f.pushSection A U).qiso_of_bijective (f.pushSection_bijective A U)

lemma pushGlobalCx_qiso : (f.pushGlobalCx A).Qiso :=
  (f.pushGlobalCx A).qiso_of_bijective (f.pushGlobalCx_bijective A)

lemma sectionsPush_qiso (U : Sh T) : (f.sectionsPush A U).Qiso :=
  (f.sectionsPush A U).qiso_of_bijective (f.sectionsPush_bijective A U)

lemma globalToPush_qiso : (f.globalToPush A).Qiso :=
  (f.globalToPush A).qiso_of_bijective (f.globalToPush_bijective A)

end Geom

namespace CxSh

namespace Hom

variable (u : A.Hom B) (v : B.Hom C) (f : Geom S T)

lemma pushSection_natural (U : Sh T) :
    (f.pushSection B U).comp ((u.push f).onSection U) =
      (u.onSection _).comp (f.pushSection A U) :=
  ((f.counitCx B).comp_onSection (u.push f).arrow (.id U) (.canonical f U)).symm.trans <|
    (Arrow.onSection_congr (u.counit_push f) (k' := (Sh.Piece.canonical f U).trans (.id _))
      (fun _ _ _ => rfl)).trans (u.arrow.comp_onSection _ _ _)

def prePush : Cx.NatX (f.pushPre A) (f.pushPre B) where
  app _ := u.onSection _
  naturality _ := rfl

lemma pushGerm_maps (q : T.pt) :
    (f.pushGermCx A q).Maps (f.pushGermCx B q) (u.prePush f) ((u.push f).app q) :=
  fun _ _ => rfl

lemma test_push_of_often (t : ExactTest) (q : T.pt) (i)
    (h : Site.OftenChart q fun U =>
      t.Holds ((u.onSection (f.overSh U)).f i) ((v.onSection (f.overSh U)).f i)) :
    t.Holds (((u.push f).app q).f i) (((v.push f).app q).f i) :=
  ((u.pushGerm_maps f q).term i).test ((v.pushGerm_maps f q).term i) t h

lemma test_push (t : ExactTest) (i)
    (h : ∀ U, t.Holds ((u.onSection (f.overSh U)).f i) ((v.onSection (f.overSh U)).f i))
    (q : T.pt) :
    t.Holds (((u.push f).app q).f i) (((v.push f).app q).f i) :=
  u.test_push_of_often v f t q i (Site.oftenChart_of_forall q h)

lemma test_push_onSection_iff (t : ExactTest) (U : Sh T) (i) :
    t.Holds (((u.push f).onSection U).f i) (((v.push f).onSection U).f i) ↔
      t.Holds ((u.onSection (f.pullSh U)).f i) ((v.onSection (f.pullSh U)).f i) :=
  t.across _ _ _ (f.pushSection_bijective A U i) (f.pushSection_bijective B U i)
    (f.pushSection_bijective C U i)
    (fun x => by simpa using Cx.Hom.congr_f (u.pushSection_natural f U) x)
    (fun x => by simpa using Cx.Hom.congr_f (v.pushSection_natural f U) x)

lemma test_H_push_of_often (t : ExactTest) (q : T.pt) (i)
    (h : Site.OftenChart q fun U =>
      t.Holds ((u.onSection (f.overSh U)).H i) ((v.onSection (f.overSh U)).H i)) :
    t.Holds (((u.push f).app q).H i) (((v.push f).app q).H i) :=
  ((u.pushGerm_maps f q).H i).test ((v.pushGerm_maps f q).H i) t h

lemma test_H_push (t : ExactTest) (i)
    (h : ∀ U, t.Holds ((u.onSection (f.overSh U)).H i) ((v.onSection (f.overSh U)).H i))
    (q : T.pt) :
    t.Holds (((u.push f).app q).H i) (((v.push f).app q).H i) :=
  u.test_H_push_of_often v f t q i (Site.oftenChart_of_forall q h)

lemma test_H_push_onSection_iff (t : ExactTest) (U : Sh T) (i) :
    t.Holds (((u.push f).onSection U).H i) (((v.push f).onSection U).H i) ↔
      t.Holds ((u.onSection (f.pullSh U)).H i) ((v.onSection (f.pullSh U)).H i) :=
  t.across _ _ _ (f.pushSection_qiso A U i) (f.pushSection_qiso B U i)
    (f.pushSection_qiso C U i)
    (fun x => by simpa using Cx.Hom.congr_H (u.pushSection_natural f U) x)
    (fun x => by simpa using Cx.Hom.congr_H (v.pushSection_natural f U) x)

lemma qisoLE_push {b : ℤ}
    (h : ∀ U, (u.onSection (f.overSh U)).QisoLE b) :
    (u.push f).QisoLE b :=
  fun q i hi => u.test_H_push (.id B) f .bij i (fun U => h U i hi) q

lemma qiso_push (h : ∀ U, (u.onSection (f.overSh U)).Qiso) :
    (u.push f).Qiso :=
  fun q i => u.test_H_push (.id B) f .bij i (fun U => h U i) q

lemma test_Rpush_onSection (U : Sh T) (t : ExactTest) (i)
    (h : ∀ p, U (f p) → ∀ j ≤ i, t.Holds ((u.app p).f j) ((v.app p).f j)) :
    t.Holds (((u.Rpush f).onSection U).f i) (((v.Rpush f).onSection U).f i) :=
  (u.god.test_push_onSection_iff v.god f t U i).mpr
    (u.test_onCochains v (f.pullSh U) t i h)

lemma test_Rpush (t : ExactTest) (i)
    (h : ∀ p j, j ≤ i → t.Holds ((u.app p).f j) ((v.app p).f j)) (q) :
    t.Holds (((u.Rpush f).app q).f i) (((v.Rpush f).app q).f i) :=
  u.god.test_push v.god f t i
    (fun U => u.test_onCochains v (f.overSh U) t i (fun p _ => h p)) q

lemma injective_Rpush_H (i)
    (hs : ∀ p j, j < i → Function.Surjective ((u.app p).H j))
    (hi : ∀ p j, j ≤ i → Function.Injective ((u.app p).H j)) (q) :
    Function.Injective (((u.Rpush f).app q).H i) :=
  u.god.test_H_push (.id _) f .inj i
    (fun U => u.injective_onCochains_H (f.overSh U) i (fun p _ => hs p) (fun p _ => hi p)) q

variable {u v} {f}

lemma QisoLE.Rpush {b} (h : u.QisoLE b) (f : Geom S T) : (u.Rpush f).QisoLE b :=
  u.god.qisoLE_push f fun _ => h.onCochains _

lemma Qiso.Rpush (h : u.Qiso) (f : Geom S T) : (u.Rpush f).Qiso :=
  u.god.qiso_push f fun _ => h.onCochains _

end Hom

variable {b : ℤ}

lemma Rpush_H_zero (A : CxSh S) (f : Geom S T) (i)
    (h : ∀ p j, j ≤ i → Subsingleton ((A.stalk p).H j)) (q) :
    Subsingleton (((f.Rpush A).stalk q).H i) :=
  (Hom.id A.god).test_H_push (.id _) f .trivial i
    (fun U => A.cochains_H_zero (f.overSh U) i (fun p _ => h p)) q

lemma IsGE.pushCx (h : A.IsGE b) (f : Geom S T) :
    (f.pushCx A).IsGE b :=
  fun q i hi => (Hom.id A).test_push (.id _) f .trivial i
    (fun U => h.sectionCx (f.overSh U) i hi) q

lemma BoundedBelow.pushCx (h : A.BoundedBelow) (f : Geom S T) :
    (f.pushCx A).BoundedBelow :=
  h.imp fun _ h => h.pushCx f

lemma IsGE.Rpush (h : A.IsGE b) (f : Geom S T) :
    (f.Rpush A).IsGE b :=
  h.god.pushCx f

lemma BoundedBelow.Rpush (h : A.BoundedBelow) (f : Geom S T) :
    (f.Rpush A).BoundedBelow :=
  h.god.pushCx f

namespace ShortExact

variable {u : A.Hom B} {v : B.Hom C}

lemma push_of_over (f : Geom S T)
    (h : ∀ U, Cx.ShortExact (u.onSection (f.overSh U)) (v.onSection (f.overSh U))) :
    ShortExact (u.push f) (v.push f) := fun q => {
  inj i := u.test_push v f .inj i (fun U => (h U).inj i) q
  exact i := u.test_push v f .exact i (fun U => (h U).exact i) q
  surj i := v.test_push (.id C) f .surj i (fun U => (h U).surj i) q }

lemma Rpush (h : ShortExact u v) (f : Geom S T) :
    ShortExact (u.Rpush f) (v.Rpush f) :=
  push_of_over f fun _ => h.onCochains _

lemma Rpush_onSection (h : ShortExact u v) (f : Geom S T) (U : Sh T) :
    Cx.ShortExact ((u.Rpush f).onSection U) ((v.Rpush f).onSection U) where
  inj i := u.test_Rpush_onSection v f U .inj i (fun p _ j _ => (h p).inj j)
  exact i := u.test_Rpush_onSection v f U .exact i (fun p _ j _ => (h p).exact j)
  surj i := v.test_Rpush_onSection (.id C) f U .surj i (fun p _ j _ => (h p).surj j)

end ShortExact

namespace Arrow

variable {B : CxSh T} {R : Site} {C : CxSh R}

def QisoLE (u : A.Arrow B) (b : ℤ) : Prop :=
  ∀ p, (u.app p).QisoLE b

variable {u : A.Arrow B} {v : B.Arrow C}

lemma Qiso.qisoLE (hu : u.Qiso) (b) : u.QisoLE b :=
  fun p => (hu p).qisoLE b

lemma QisoLE.mono (hu : u.QisoLE b) {a} (e : a ≤ b) : u.QisoLE a :=
  fun p => (hu p).mono e

lemma QisoLE.comp (hv : v.QisoLE b) (hu : u.QisoLE b) : (v.comp u).QisoLE b :=
  fun p => (hv p).comp (hu _)

lemma QisoLE.cancel_right (hu : u.QisoLE b) (h : (v.comp u).QisoLE b) : v.QisoLE b :=
  fun p => (hu _).cancel_right (h p)

lemma QisoLE.cancel_surjective (hv : v.QisoLE b) (hs : Function.Surjective v.base)
    (h : (v.comp u).QisoLE b) : u.QisoLE b := by
  intro q
  obtain ⟨p,rfl⟩ := hs q
  exact (hv p).cancel_left (h p)

end Arrow

lemma Hom.QisoLE.arrow {u : A.Hom B} (hu : u.QisoLE b) : u.arrow.QisoLE b := hu

end CxSh
end OAI.NumberTheory.Transcendence
