module

import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact

public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArSky
public import OAI.NumberTheory.Transcendence.Deep.PBC.Cech
public import OAI.NumberTheory.Transcendence.Deep.PBC.ExcSpec
import OAI.NumberTheory.Transcendence.Deep.Primitive.HCover
import OAI.NumberTheory.Transcendence.Geo.Cx.TowerDies
import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect

/-!
# Descent criterion

On SchFT over a field, consider bounded below complex presheaves satisfying
excision and single-map proper-surjective Čech descent. This includes
étale cochains with torsion constant coefficients (by the PBC package)
and also complexes which are termwise products of h-skyscrapers.
Quasi-isomorphisms between such presheaves can be detected on h-stalks.

We give the criterion with points `w : ArPt k` and explicit local-qiso
condition as in `LocQiso`. The proof is similar in spirit to that in
`Deligne/ValDetect` (which concerns a different topology).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep
open CategoryTheory AlgebraicGeometry Opposite

variable {k : Type} [Field k] {X Y : SchFT k}

namespace HNerve

variable (f : Y ⟶ X)

abbrev rel : SFT X.X := ⟨_, f.hom⟩

abbrev obj (n : ℕ) : SchFT k :=
  ⟨_, ((rel f).power n).π ≫ X.π⟩

def base (n : ℕ) : obj f n ⟶ X := ⟨_, rfl⟩

variable {n : ℕ}

def proj (i : Fin n) : obj f n ⟶ Y := ⟨((rel f).powerProj i).hom, by
  rw [← f.over]
  exact ((rel f).powerProj i).over_assoc _⟩

def face (i : Fin (n+1)) : obj f (n+1) ⟶ obj f n :=
  ⟨((rel f).dropPower i).hom, ((rel f).dropPower i).over_assoc _⟩

lemma proj_base (i : Fin n) : proj f i ≫ f = base f n :=
  SFT.Hom.ext ((rel f).powerProj i).over

lemma face_base (i : Fin (n+1)) : face f i ≫ base f n = base f (n+1) :=
  SFT.Hom.ext ((rel f).dropPower i).over

lemma face_proj (i : Fin (n+1)) (j : Fin n) :
    face f i ≫ proj f j = proj f (i.succAbove j) :=
  SFT.Hom.ext ((rel f).dropPower_hom_proj ..)

instance : IsIso (base f 0) :=
  have : IsIso (base f 0).hom := inferInstanceAs (IsIso (𝟙 X.X))
  SFT.isIso_of_hom (base f 0)

lemma face_face {i j : Fin (n+1)} (h : i ≤ j) :
    face f j.succ ≫ face f i = face f i.castSucc ≫ face f j :=
  let e := congrArg SFT.Hom.hom ((rel f).dropPower_dropPower h)
  SFT.Hom.ext e

@[implicit_reducible] def semi (F : (SchFT k)ᵒᵖ ⥤ Cx) :
    Cx.Semi (fun n => F.obj (op (obj f (n+1)))) where
  face i := F.map (face f i).op
  face_face h := by rw [← Cx.comp_eq, ← Cx.comp_eq, ← F.map_comp, ← F.map_comp,
    ← op_comp, ← op_comp, face_face f h]

variable (F : (SchFT k)ᵒᵖ ⥤ Cx)

lemma isAug : (semi f F).IsAug (F.map (base f 1).op) := by
  unfold Cx.Semi.IsAug semi
  dsimp only
  simp only [← Cx.comp_eq, ← F.map_comp, ← op_comp, face_base]

abbrev aug : F.obj (op X) ⟶ₖ (semi f F).tot := (semi f F).aug _ (isAug f F)

end HNerve

open HNerve

structure HDescent (F : (SchFT k)ᵒᵖ ⥤ Cx) : Prop where
  bd : Cx.BoundedBelowF F
  mv : Deligne.MV F
  proper {X Y : SchFT k} (f : Y ⟶ X) [IsProper f.hom] [Surjective f.hom] :
    (aug f F).Qiso

universe u

lemma HDescent.et [EtCechDescent.{u}] [EtExcision.{u}]
    {M : Type u} [AddCommGroup M] (h : IsAddTorsion M) :
    HDescent (Et.via (SFT.forget (Sp k)) M) where
  bd := ⟨0, fun _ => (Et.coeff_isGE M _).Rsections⟩
  mv := {
    empty := by
      intro X h n
      have : Subsingleton ((Et.cochain M X.X).E n) := by
        refine ⟨fun a b => ?_⟩
        apply CxSh.section_ext
        intro p _
        exact isEmptyElim (OverPoint.center p)
      exact inferInstanceAs (Subsingleton ((Et.cochain M X.X).H n))
    square e sq := EtExcision.isCart sq e.isExcision h
  }
  proper f hp hs := @EtCechDescent.proper _ _ (rel f) hp hs _ _ h

namespace HNerve

variable (f : Y ⟶ X) {w : ArPt k} {n : ℕ}

private lemma ext_pt {x y : w.on (obj f n)}
    (hb : (base f n).pt x = (base f n).pt y)
    (h : ∀ i, (proj f i).pt x = (proj f i).pt y) :
    x = y :=
  Subtype.ext <| SFT.power_pt_hom_ext (A := rel f)
    (congrArg Subtype.val hb) (fun i => congrArg Subtype.val (h i))

private lemma tuple (x : w.on X) (y : Fin n → w.on Y) (h : ∀ i, f.pt (y i) = x) :
    ∃ t : w.on (obj f n), (base f n).pt t = x ∧ ∀ i, (proj f i).pt t = y i := by
  let t := SFT.powerPt (A := rel f)
    (fun i => ⟨_, congrArg Subtype.val (h i)⟩)
  exact ⟨⟨t.val, by rw [← (base f n).over, Scheme.pt.pt_comp]; exact
    (congrArg X.π.pt t.prop).trans x.prop⟩,
    Subtype.ext t.prop, fun i => Subtype.ext (SFT.powerPt_hom_proj ..)⟩

private lemma insert (s : w.on X → w.on Y) (hs : ∀ x, f.pt (s x) = x) :
    ∃ I : ∀ n, w.on (obj f n) → w.on (obj f (n+1)),
      (∀ n t, (face f 0).pt (I n t) = t) ∧
      ∀ n t (i : Fin (n+1)), (face f i.succ).pt (I _ t) = I n ((face f i).pt t) := by
  choose I hb hp using fun n (t : w.on (obj f n)) =>
    tuple f ((base f n).pt t) (Fin.cons (s _) (fun i => (proj f i).pt t)) (by
      refine Fin.cases (by simpa using hs ((base f n).pt t)) (fun i => ?_)
      rw [Fin.cons_succ, ← SFT.pt_comp, proj_base])
  refine ⟨I, fun n t => ext_pt f ?_ (fun i => ?_), fun n t i => ext_pt f ?_ ?_⟩
  · rw [← SFT.pt_comp, face_base, hb]
  · rw [← SFT.pt_comp, face_proj, hp]
    simp
  · rw [← SFT.pt_comp, face_base, hb, hb, ← SFT.pt_comp, face_base]
  · intro j
    rw [← SFT.pt_comp, face_proj, hp, hp]
    cases j using Fin.cases with
    | zero => simp [← SFT.pt_comp, face_base]
    | succ j => simp [← SFT.pt_comp, face_proj]

private lemma lift (hf : ∀ x : w.on X, ∃ y, f.pt y = x) (n : ℕ) (x : w.on X) :
    ∃ t, (base f n).pt t = x := by
  obtain ⟨y, hy⟩ := hf x
  obtain ⟨t, ht, -⟩ := tuple f x (fun _ : Fin n => y) (fun _ => hy)
  exact ⟨_, ht⟩

open Cx.Semi

variable (hf : ∀ (w : ArPt k) (x : w.on X), ∃ y, f.pt y = x)
variable {F : (SchFT k)ᵒᵖ ⥤ Cx} (hF : ArPair.Skyscraper F)
include hf hF

private lemma injective_aug (m : ℤ) :
    Function.Injective ((F.map (base f 1).op).f m) := by
  obtain ⟨I,W,G,e,he⟩ := hF m
  intro a b h
  refine (e _).injective (funext fun i => funext fun x => ?_)
  obtain ⟨t, rfl⟩ := lift f (hf (W i)) 1 x
  rw [← he, ← he, h]

private abbrev diff (F : (SchFT k)ᵒᵖ ⥤ Cx) (p : ℕ) :
    F.obj (op (obj f p)) ⟶ₖ F.obj (op (obj f (p+1))) :=
  alt (fun i => F.map (face f i).op)

private lemma row (p : ℕ) (m : ℤ) (x)
    (hx : (diff f F (p+1)).f m x = 0) :
    ∃ y, (diff f F p).f m y = x := by
  obtain ⟨I,W,G,e,he⟩ := hF m
  choose s hs using fun i => hf (W i)
  choose J hJ hJ' using fun i => insert f (s i) (hs i)
  obtain ⟨y, hy⟩ := (e (obj f p)).surjective (fun i t => e _ x i (J i p t))
  refine ⟨y, (e _).injective (funext fun i => funext fun t => ?_)⟩
  have eval (n : ℕ) (z) (a) :
      e _ ((diff f F n).f m z) i a =
        alt (fun j => e _ z i ((face f j).pt a)) := by
    let g : _ →+ G i := {
      toFun u := e (obj f (n+1)) u i a
      map_zero' := by simp
      map_add' := by simp
    }
    rw [diff, alt_f, alt_apply]
    exact (map_alt g _).trans (congrArg alt (funext fun _ => he _ z i a))
  have h := eval (p+1) x (J i _ t)
  rw [hx, map_zero, Pi.zero_apply, Pi.zero_apply, alt_succ, hJ, eq_comm, sub_eq_zero] at h
  rw [eval, h]
  simp only [hy, hJ']

lemma skyscraper_aug (bd : Cx.BoundedBelowF F) : (aug f F).Qiso := by
  obtain ⟨b, hb⟩ := bd
  refine Cx.Tower.qiso_aug _ _ (fun _ => hb _) (injective_aug f hf hF) ?_ ?_
  · intro m x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := row f hf hF 0 m x hx
      refine ⟨(F.map (inv (base f 0)).op).f m y, ?_⟩
      rw [← hy, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_f, ← Cx.comp_eq,
        ← F.map_comp, ← op_comp, ← face_base f (0 : Fin 1),
        Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      simp [diff, alt_succ]
    · rintro ⟨y, rfl⟩
      exact Cx.Hom.congr_f (isAug f F).w y
  · intro p m x
    refine ⟨row f hf hF (p+1) m x, ?_⟩
    rintro ⟨y, rfl⟩
    exact Cx.Hom.congr_f ((semi f F).tower.d_d p) y

end HNerve

lemma HDescent.of_skyscraper {F : (SchFT k)ᵒᵖ ⥤ Cx}
    (hF : ArPair.Skyscraper F) (bd : Cx.BoundedBelowF F) : HDescent F where
  bd := bd
  mv := hF.mv
  proper f _ _ := skyscraper_aug f (fun w x => by
    obtain ⟨y, hy⟩ := HCover.lift_proper f.hom w.W x.val
    exact ⟨⟨y, by rw [← f.over, Scheme.pt.pt_comp, hy, x.prop]⟩, Subtype.ext hy⟩)
    hF bd

namespace HDescent

variable {F : (SchFT k)ᵒᵖ ⥤ Cx} {G : (SchFT k)ᵒᵖ ⥤ Cx}

private lemma proper_injective (hF : HDescent F) (hG : HDescent G)
    (u : Cx.NatX F G) (n : ℤ)
    (ih : ∀ i, i < n → ∀ Z, Subsingleton ((u.fiberX.obj Z).H i))
    (f : Y ⟶ X) [IsProper f.hom] [Surjective f.hom] :
    Function.Injective ((u.fiberX.map f.op).H n) := by
  let g : (semi f F).Hom (semi f G) := {
    app _ := u.app _
    comm _ := u.naturality _
  }
  have qa := Cx.Tower.Hom.qiso_augFiber (f := g.tower) _ _
    (isAug f F).w (isAug f G).w (s := u.app (op X))
    (u.naturality _).symm (hF.proper f) (hG.proper f)
  have inj := g.tower.fiber.edge_injective n (fun _ =>
    g.tower.fiber.exact_H_subsingleton _ (ih _ (by rw [Cx.Tower.vdeg]; omega) _))
  intro x y h
  apply (qa n).injective
  apply inj
  simp only [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, Cx.Tower.π_aug]
  change (u.fiberX.map (base f 1).op).H n x = (u.fiberX.map (base f 1).op).H n y
  rw [← proj_base f (0 : Fin 1)]
  simp [h]

private lemma zar_id {S : Sieve X} (hz : HCover.Zar S)
    (he : ∀ {Y : SchFT k} (g : Y ⟶ X), IsEmpty Y.X → S g)
    (hc : ∀ {Y Z W : SchFT k} (g : Y ⟶ X) (i : Z ⟶ Y) (j : W ⟶ Y),
      IsMVExcision i.hom j.hom → S (i ≫ g) → S (j ≫ g) → S g) :
    S (𝟙 X) := by
  have (U : X.X.Opens) : IsSFT (U.ι ≫ X.π) := {}
  let T (U : X.X.Opens) : SchFT k := ⟨_, U.ι ≫ X.π⟩
  let r (U : X.X.Opens) : T U ⟶ X := ⟨U.ι, rfl⟩
  let m {U V : X.X.Opens} (h : U ≤ V) : T U ⟶ T V :=
    ⟨X.X.homOfLE h, Scheme.homOfLE_ι_assoc ..⟩
  have eq {U V} (h : U ≤ V) : m h ≫ r V = r U := SFT.Hom.ext (Scheme.homOfLE_ι _ h)
  obtain ⟨U, hU, max⟩ := wellFounded_gt.has_min {U | S (r U)}
    ⟨⊥, he _ ⟨fun x => x.prop⟩⟩
  suffices U = ⊤ by
    subst U
    have : IsIso (r ⊤).hom := inferInstanceAs (IsIso X.X.topIso.hom)
    have := SFT.isIso_of_hom (r ⊤)
    rw [← IsIso.inv_hom_id (r ⊤)]
    exact S.downward_closed hU _
  refine top_unique fun x _ => ?_
  obtain ⟨Y, f, _, hf, hx⟩ := hz x
  let V := f.hom.opensRange
  have hV : S (r V) := by
    have hv : Set.range V.ι ⊆ Set.range f.hom := by rw [Scheme.Opens.range_ι]; exact subset_rfl
    let g : T V ⟶ Y := ⟨IsOpenImmersion.lift _ _ hv, by
      rw [← f.over, IsOpenImmersion.lift_fac_assoc]⟩
    rw [← show g ≫ f = r V from SFT.Hom.ext (IsOpenImmersion.lift_fac _ _ hv)]
    exact S.downward_closed hf g
  have hs := hc (r (U ⊔ V)) (m le_sup_left) (m le_sup_right) (.inr (.union U V))
    (by rw [eq]; exact hU) (by rw [eq]; exact hV)
  have : U ⊔ V ≤ U := by
    by_contra h
    exact max _ hs (lt_of_le_not_ge le_sup_left h)
  exact (le_sup_right.trans this) hx

variable {B : Type} [CommRing B] {ι : B →+* k}
variable (u : Cx.NatX F G)

open ArPair

private def kill (n : ℤ) (x : (u.fiberX.obj (op X)).H n) : Sieve X where
  arrows _ f := (u.fiberX.map f.op).H n x = 0
  downward_closed := by
    intro Y Z f h g
    simp [h]

-- Like Deligne.fiber_local.

private lemma local_cover (hu : LocQiso (u.whisker (ArPair.left ι).op))
    (n : ℤ) (α : (u.fiberX.obj (op X)).H n) :
    HCover (kill u n α) := by
  intro w x
  obtain ⟨Y,f,y,e,h⟩ := hu.inj w (ArPair.trivial ι X) x n
    ((Cx.fiber.π (u.app (op X))).H n α)
    (((Cx.fiber.les (u.app (op X))).mid n).apply_apply_eq_zero α)
  let l : Y.X ⟶ X := f.left
  change l.pt y = x at e
  change (F.map l.op).H n _ = 0 at h
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← Cx.fiber.π_map _ _ (u.naturality l.op).symm, Cx.Hom.comp_H] at h
  obtain ⟨β,d⟩ := ((Cx.fiber.les _).left (sub_add_cancel n 1)
    ((u.fiberX.map l.op).H n α)).mp h
  obtain ⟨Z,g,z,t,hβ⟩ := hu.surj w Y y _ β
  refine ⟨Z.X, g.left ≫ l, z, ?_, by rw [SFT.pt_comp, t, e]⟩
  change (u.fiberX.map (g.left ≫ l).op).H n α = 0
  rw [op_comp, u.fiberX.map_comp, Cx.comp_eq, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply, ← d]
  exact (Cx.fiber.naturality _ _ (u.naturality g.left.op).symm _ _).symm.trans
    (((Cx.fiber.les _).right _ _).mpr hβ)

/-- Local to global for h descent. The local condition is used only to
kill any error class over an h cover sieve. -/
theorem qiso (hF : HDescent F) (hG : HDescent G)
    (hu : LocQiso (u.whisker (ArPair.left ι).op)) : u.Qiso := by
  suffices ∀ n X, Subsingleton ((u.fiberX.obj X).H n) from
    fun X => Cx.fiber.acyclic_iff.mp (fun n => this n X)
  have mv := hF.mv.fiber u hG.mv
  obtain ⟨b,hb⟩ := hF.bd.fiberX u hG.bd
  intro n
  induction n using (measure (fun n : ℤ => (n-b+1).toNat)).wf.induction with | h n ih =>
  by_cases h : n < b
  · intro X
    have := hb X n h
    infer_instance
  have prev (i : ℤ) (hi : i < n) := ih i (show (i-b+1).toNat < (n-b+1).toNat by omega)
  rintro ⟨X⟩
  refine subsingleton_of_forall_eq 0 fun α => ?_
  obtain ⟨Y, f, _, _, hz⟩ := HCover.iff_proper.mp (local_cover u hu n α)
  apply proper_injective hF hG u n prev f
  rw [map_zero, ← Category.id_comp f]
  refine zar_id hz ?_ ?_
  · intro Z _ he
    have := mv.empty he n
    exact Subsingleton.elim _ _
  · intro Z _ _ g i j exc hi hj
    change (u.fiberX.map ((i ≫ g) ≫ f).op).H n α = 0 at hi
    change (u.fiberX.map ((j ≫ g) ≫ f).op).H n α = 0 at hj
    apply (mv.square exc (SFT.pullback_hom i j)).joint_inj
      (sub_add_cancel n 1) (prev _ (by omega) _)
    · simpa using hi
    · simpa using hj

end HDescent
end OAI.NumberTheory.Transcendence.Deep
