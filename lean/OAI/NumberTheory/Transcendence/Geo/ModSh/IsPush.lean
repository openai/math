module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Push

/-!
# Detecting pushforwards

A map `u : f⁻¹B → A` exhibits `B` as `f_* A` iff its transpose is
bijective on stalks. Tests on chart sections, universal property, and
composition for this condition (`Geom.IsPush`). This file doesn't require
any additive structure; later used also for modules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

variable {X : Site} {Y : Site} {Z : Site}

namespace Sheets.Hom

variable {A : X.pt → Type*} {B : X.pt → Type*} {D : X.pt → Type*}
  {a : Sheets A} {b : Sheets B} (g : a.Hom b)

lemma postcomp_injective (h : ∀ p, Injective (g p)) (d : Sheets D) :
    Injective (fun u : d.Hom a ↦ g.comp u) :=
  fun _ _ e ↦ Hom.ext <| funext fun p ↦ funext fun x ↦
    h p (congrArg (fun u : d.Hom b ↦ u p x) e)

lemma precomp_bijective (h : ∀ p, Bijective (g p)) (d : Sheets D) :
    Bijective (fun u : b.Hom d ↦ u.comp g) := by
  let e p := Equiv.ofBijective (g p) (h p)
  let k : b.Hom a := ⟨fun p ↦ (e p).symm, fun _ _ hs ↦
    g.map.reflect (fun p ↦ (h p).injective)
      (hs.congr fun p _ ↦ ((e p).apply_symm_apply _).symm)⟩
  exact (show b.Hom d ≃ a.Hom d from {
    toFun u := u.comp g
    invFun u := u.comp k
    left_inv u := by ext p x; exact congrArg (u p) ((e p).apply_symm_apply x)
    right_inv u := by ext p x; exact congrArg (u p) ((e p).symm_apply_apply x)
  }).bijective

lemma postcomp_bijective (h : ∀ p, Bijective (g p)) (d : Sheets D) :
    Bijective (fun u : d.Hom a ↦ g.comp u) := by
  have hi := fun p ↦ (h p).injective
  refine ⟨g.postcomp_injective hi d, fun u ↦ ?_⟩
  choose w hw using fun p x ↦ (h p).surjective (u p x)
  exact ⟨⟨w, fun _ _ hs ↦ g.map.reflect hi ((u.map hs).congr fun p x ↦
    (hw p _).symm)⟩, Hom.ext (funext fun p ↦ funext (hw p))⟩

lemma injective_iff_sec :
    (∀ p, Injective (g p)) ↔ ∀ U, Injective (fun s : a.Sec U ↦ g.comp s) := by
  refine ⟨fun h _ ↦ g.postcomp_injective h _, ?_⟩
  intro h p x y he
  obtain ⟨U, z, s, rfl⟩ := a.exists_sec x
  obtain ⟨V, z, i, rfl, t, rfl⟩ := a.exists_sec_over z y
  obtain ⟨W, z, j, rfl, heW⟩ :=
    local_res_eq z (g.comp (s.res i)) (g.comp t) he
  have he' : (s.res i).res j = t.res j := h W heW
  exact congrArg (fun u : a.Sec W ↦ u p z) he'

lemma bijective_iff_sec :
    (∀ p, Bijective (g p)) ↔ ∀ U, Bijective (fun s : a.Sec U ↦ g.comp s) := by
  refine ⟨fun h _ ↦ g.postcomp_bijective h _, ?_⟩
  intro h p
  refine ⟨g.injective_iff_sec.mpr (fun U ↦ (h U).injective) p, fun y ↦ ?_⟩
  obtain ⟨U, x, t, rfl⟩ := b.exists_sec y
  obtain ⟨s, rfl⟩ := (h U).surjective t
  exact ⟨s p x, rfl⟩

end Sheets.Hom

namespace Geom

variable (f : Geom X Y)
  {A : X.pt → Type*} {B : Y.pt → Type*} {C : Z.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}
  {D : Y.pt → Type*} {d : Sheets D}

/-- The morphism `u : f⁻¹ B → A` exhibits `B` as `f_* A`. -/
def IsPush (u : (f.pullSheets b).Hom a) : Prop :=
  ∀ q, Bijective (f.transpose u q)

lemma isPush_counit (a : Sheets A) : f.IsPush (f.counit a) := by
  intro q
  rw [transpose_counit]
  exact bijective_id

variable {f} {u : (f.pullSheets b).Hom a}

lemma IsPush.bijective (hu : f.IsPush u) (d : Sheets D) :
    Bijective (fun v : d.Hom b ↦ u.comp (f.pullHom v)) := by
  have he : (fun v : d.Hom b ↦ u.comp (f.pullHom v)) =
      (f.adj d a).symm ∘ (f.transpose u).comp := by
    funext v
    ext p x
    exact (f.counit_transpose u p (v _ x)).symm
  rw [he]
  exact (f.adj d a).symm.bijective.comp ((f.transpose u).postcomp_bijective hu d)

lemma IsPush.ext (hu : f.IsPush u) {v w : d.Hom b}
    (h : ∀ p x, u p (v (f p) x) = u p (w (f p) x)) : v = w :=
  (hu.bijective d).injective (Sheets.Hom.ext <| funext fun p ↦ funext (h p))

lemma isPush_iff_sec :
    f.IsPush u ↔ ∀ U : Y.Obj, Bijective (fun s : b.Sec U ↦ u.comp (f.pullSec s)) := by
  unfold IsPush
  rw [Sheets.Hom.bijective_iff_sec]
  refine forall_congr' fun U ↦ ?_
  have he : (fun s : b.Sec U ↦ u.comp (f.pullSec s)) =
      f.fromPushSec ∘ (f.transpose u).comp := by
    funext s
    ext p x
    exact (f.counit_transpose u p (s _ x)).symm
  rw [he]
  symm
  apply Bijective.of_comp_iff'
  exact (show (f.pushSheets a).Sec U ≃ (f.over U).Hom a from {
    toFun := f.fromPushSec
    invFun := f.pushSec
    left_inv := f.pushSec_fromPushSec
    right_inv := f.fromPushSec_pushSec }).bijective

lemma IsPush.bijective_sec (hu : f.IsPush u) (U : Y.Obj) :
    Bijective (fun s : b.Sec U ↦ u.comp (f.pullSec s)) :=
  isPush_iff_sec.mp hu U

/-- Lift a morphism through an arbitrary model of the pushforward. -/
def IsPush.lift (hu : f.IsPush u) (w : (f.pullSheets d).Hom a) : d.Hom b :=
  ((hu.bijective d).surjective w).choose

lemma IsPush.lift_apply (hu : f.IsPush u) (w : (f.pullSheets d).Hom a)
    (p : X.pt) (x : D (f p)) :
    u p (hu.lift w (f p) x) = w p x :=
  congrArg (fun z : (f.pullSheets d).Hom a ↦ z p x)
    ((hu.bijective d).surjective w).choose_spec

lemma IsPush.ext₂ (hu : f.IsPush u)
    {E : Y.pt → Type*} {e : Sheets E} {v w : ∀ q, D q → E q → B q}
    (hv : d.Map₂ e b v) (hw : d.Map₂ e b w)
    (h : ∀ p x y, u p (v (f p) x y) = u p (w (f p) x y))
    (q : Y.pt) (x : D q) (y : E q) : v q x y = w q x y := by
  obtain ⟨U, z, s, rfl⟩ := d.exists_sec x
  obtain ⟨V, z, i, rfl, t, rfl⟩ := e.exists_sec_over z y
  have he : hv.post (s.res i) t = hw.post (s.res i) t := hu.ext (fun _ _ ↦ h _ _ _)
  exact congrArg (fun r : b.Sec V ↦ r q z) he

lemma IsPush.ext₀ (hu : f.IsPush u) {v w : ∀ q, B q}
    (hv : b.Global v) (hw : b.Global w)
    (h : ∀ p, u p (v (f p)) = u p (w (f p))) (q : Y.pt) : v q = w q := by
  have he : b.mkGlobal v hv = b.mkGlobal w hw := hu.ext (fun _ _ ↦ h _)
  exact congrArg (fun r : b.Sections ↦ r q ()) he


lemma IsPush.comp_iff (hu : f.IsPush u)
    {g : Geom Y Z} (v : (g.pullSheets c).Hom b)
    (w : ((g.comp f).pullSheets c).Hom a)
    (hw : ∀ p x, w p x = u p (v (f p) x)) :
    (g.comp f).IsPush w ↔ g.IsPush v := by
  rw [isPush_iff_sec, isPush_iff_sec]
  refine forall_congr' fun U ↦ ?_
  have he : (fun s : c.Sec U ↦ w.comp ((g.comp f).pullSec s)) =
      (fun t : (g.over U).Hom b ↦ u.comp (f.pullHom t)) ∘ (fun s ↦ v.comp (g.pullSec s)) := by
    funext s
    ext p x
    exact hw p (s _ x)
  rw [he]
  exact (hu.bijective (g.over U)).of_comp_iff' _

lemma IsPush.precomp_iff (hu : f.IsPush u) (v : d.Hom b) :
    f.IsPush (u.comp (f.pullHom v)) ↔ ∀ q, Bijective (v q) := by
  rw [isPush_iff_sec, Sheets.Hom.bijective_iff_sec]
  exact forall_congr' fun U ↦ (hu.bijective_sec U).of_comp_iff' v.comp

lemma IsPush.lift_bijective (hu : f.IsPush u) {w : (f.pullSheets d).Hom a}
    (hw : f.IsPush w) : ∀ q, Bijective (hu.lift w q) := by
  have he : u.comp (f.pullHom (hu.lift w)) = w :=
    Sheets.Hom.ext (funext fun p ↦ funext (hu.lift_apply w p))
  rw [← hu.precomp_iff, he]
  exact hw

lemma isPush_id_iff (u : ((id Y).pullSheets d).Hom b) :
    (id Y).IsPush u ↔ ∀ q, Bijective (u q) := by
  let v : d.Hom b := ⟨u, by rw (occs := .pos [1]) [← pull_id d]; exact u.map⟩
  exact isPush_iff_sec.trans v.bijective_iff_sec.symm

lemma IsPush.bijective_over (hu : f.IsPush u)
    {E : X.pt → Type*} {e : Sheets E}
    (k : e.Hom (f.pullSheets d)) (hk : ∀ p, Bijective (k p)) :
    Bijective (fun v : d.Hom b ↦ u.comp ((f.pullHom v).comp k)) :=
  (k.precomp_bijective hk _).comp (hu.bijective d)

end Geom

end OAI.NumberTheory.Transcendence
