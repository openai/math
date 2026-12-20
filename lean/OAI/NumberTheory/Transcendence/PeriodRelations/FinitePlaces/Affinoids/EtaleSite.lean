module

import Mathlib.RingTheory.RingHom.Finite

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Étale site geometry

* Cut (binary rational subdomain): exists, pullback.
* FinEt: pullback (algebraic base change); sections.
* Et: pullback, smooth source over smooth, cancellation.
* Consequences for the site on smooth affinoids, covers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids

open TateAlgebra CategoryTheory

variable {s : Flavor} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
open Limits MonoidalCategory CartesianMonoidalCategory

namespace Space

variable {W X Y Z T : Space s K}

/-- Inequality on a whole space. -/
def Le (X : Space s K) (a b : X.A) : Prop := ∀ x : X.Points, ‖x a‖ ≤ ‖x b‖

lemma Le.map {a b : X.A} (h : Le X a b) (f : T ⟶ X) : Le T (f.algh a) (f.algh b) :=
  fun x => h (x.comp f.algh)

lemma Le.of_map {a b : X.A} {f : T ⟶ X} (h : Thick f) (h' : Le T (f.algh a) (f.algh b)) :
    Le X a b := by
  intro x
  obtain ⟨y, rfl⟩ := h.points x
  exact h' y

lemma Le.of_eq {a b : X.A} (t : X.plus) (e : b * t = a) : Le X a b := by
  intro x
  rw [← e, map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (t.property x)

lemma le_one {a : X.A} : Le X a 1 ↔ a ∈ X.plus := by simp [Le, mem_plus]

namespace Cut

variable {a b : Y.A} {f : X ⟶ Y}

lemma le (h : Cut f a b) : Le X (f.algh a) (f.algh b) := h.maps

lemma mono (h : Cut f a b) : Mono f :=
  ⟨fun g _ e => (h.lift (g ≫ f) (h.le.map g)).unique rfl e.symm⟩

lemma lifts (h : Cut f a b) (g : T ⟶ Y) (e : Le T (g.algh a) (g.algh b)) :
    ∃ l, l ≫ f = g := (h.lift g e).exists

lemma pull (h : Cut f a b) {g : Z ⟶ Y} {p : T ⟶ X} {q : T ⟶ Z}
    (P : IsPullback p q f g) : Cut q (g.algh a) (g.algh b) where
  coprime := h.coprime.map g.algh.toRingHom
  maps := by
    change Le T ((q ≫ g).algh a) ((q ≫ g).algh b)
    rw [← P.w]
    exact h.le.map p
  lift k hk := by
    have := P.mono_snd_of_mono h.mono
    obtain ⟨l, hl⟩ := h.lifts (k ≫ g) hk
    exact ⟨_, P.lift_snd _ _ hl, fun _ e => (cancel_mono q).mp (e.trans (P.lift_snd _ _ hl).symm)⟩

lemma smooth (h : Cut f a b) (s : Y.Smooth) : X.Smooth := by
  have := h.mono
  intro U V i surj sq g
  obtain ⟨k, hk⟩ := s i surj sq (g ≫ f)
  obtain ⟨l, hl⟩ := h.lifts k (Le.of_map (f := i) ⟨surj, sq⟩ (by
    change Le U ((i ≫ k).algh a) ((i ≫ k).algh b)
    rw [hk]
    exact h.le.map g))
  exact ⟨l, by rw [← cancel_mono f, Category.assoc, hl, hk]⟩
end Cut

section
variable [CompleteSpace K] [IsAlgClosed K]

lemma Le.unit {a b : X.A} (h : Le X a b) (c : IsCoprime a b) : IsUnit b := by
  apply Space.unit
  intro x e
  have k := h x
  rw [e, norm_zero, norm_le_zero_iff] at k
  obtain ⟨u, v, g⟩ : IsCoprime (x a) (x b) := c.map x.toRingHom
  simp [e, k] at g

lemma Le.div {a b : X.A} (h : Le X a b) (c : IsCoprime a b) :
    ∃ t : X.plus, b * t = a := by
  have u := h.unit c
  obtain ⟨d, e⟩ : b ∣ a := u.dvd
  refine ⟨⟨d, fun x => ?_⟩, e.symm⟩
  have h' := h x
  rw [e, map_mul, norm_mul] at h'
  exact le_of_mul_le_mul_left (h'.trans (mul_one _).ge) (norm_pos_iff.mpr (u.map x).ne_zero)

lemma le_point {a b : X.A} (x : X.Points) :
    Le _ ((point x).algh a) ((point x).algh b) ↔ ‖x a‖ ≤ ‖x b‖ := by
  show (∀ y : K →ₐ[K] K, ‖y (x a)‖ ≤ ‖y (x b)‖) ↔ _
  exact ⟨fun h => h (.id ..), fun h y => by rw [Subsingleton.elim y (.id ..)];exact h⟩

lemma cut_exists {a b : X.A} (c : IsCoprime a b) : ∃ (Y : Space s K) (f : Y ⟶ X), Cut f a b := by
  let B := ball s K Unit
  let p := fst X B
  let q := snd X B
  let I := Ideal.span ({p.algh b * q.coords () - p.algh a} : Set (X ⊗ B).A)
  have criterion {T} (m : T ⟶ X ⊗ B) :
      I ≤ RingHom.ker m.algh ↔ (m ≫ p).algh b * (m ≫ q).coords () = (m ≫ p).algh a := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, map_mul, sub_eq_zero]
    rfl
  let i := immersion _ I
  refine ⟨_, i ≫ p, c, Le.of_eq _ ((criterion i).mp (immersion_ker I).ge), ?_⟩
  intro T g h
  change Le _ _ _ at h
  have c' : IsCoprime (g.algh a) (g.algh b) := c.map g.algh.toRingHom
  obtain ⟨t, e⟩ := h.div c'
  let m := lift g (toBall (fun _ : Unit => t))
  have mp : m ≫ p = g := lift_fst ..
  have mq : (m ≫ q).coords () = t := by rw [lift_snd, coords_toBall]
  obtain ⟨l, hl⟩ := lifts_immersion I m (by rw [criterion, mp, mq, e])
  refine ⟨l, by dsimp;rw [← Category.assoc, hl, mp], ?_⟩
  intro k hk
  rw [← cancel_mono i, hl]
  have kp : (k ≫ i) ≫ p = g := (Category.assoc ..).trans hk
  apply CartesianMonoidalCategory.hom_ext _ _ (kp.trans mp.symm)
  apply ball_ext
  rintro ⟨⟩
  rw [mq]
  apply Subtype.ext
  rw [← (h.unit c').mul_right_inj, e]
  have kq := (criterion (k ≫ i)).mp ((immersion_ker I).ge.trans (comp_ker_le k i))
  rwa [kp] at kq

end

namespace FinEt

variable {f : X ⟶ Y}

lemma iso (f : X ⟶ Y) [IsIso f] : FinEt f :=
  ⟨.of_surjective _ (bijective_of_iso f).2, .of_bijective (bijective_of_iso f)⟩

lemma comp {g : Y ⟶ Z} (h : FinEt f) (k : FinEt g) : FinEt (f ≫ g) :=
  ⟨h.finite.comp k.finite, RingHom.Etale.stableUnderComposition _ _ k.etale h.etale⟩

lemma formally (h : FinEt f) : f.algh.toRingHom.FormallyEtale :=
  letI := f.algh.toRingHom.toAlgebra
  h.etale.toAlgebra.formallyEtale

lemma of_formally [CompleteSpace K] (h : f.algh.toRingHom.Finite)
    (k : f.algh.toRingHom.FormallyEtale) : FinEt f :=
  letI := f.algh.toRingHom.toAlgebra
  haveI : Module.Finite Y.A X.A := h
  ⟨h, show Algebra.Etale Y.A X.A from ⟨k, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩⟩

lemma section' [CompleteSpace K] (h : FinEt f) {s : Y ⟶ X} (e : s ≫ f = 𝟙 _) : FinEt s := by
  have H : FinEt (s ≫ f) := e.symm ▸ iso (𝟙 _)
  exact of_formally (.of_surjective _ fun y => ⟨_, DFunLike.congr_fun (congrArg Hom.algh e) y⟩)
    (RingHom.FormallyEtale.of_comp h.etale.formallyUnramified H.formally)

lemma smooth (h : FinEt f) (s : Y.Smooth) : X.Smooth := by
  intro U V i surj sq g
  obtain ⟨k, hk⟩ := s i surj sq (g ≫ f)
  algebraize [f.algh.toRingHom, k.algh.toRingHom, (g ≫ f).algh.toRingHom]
  have : Algebra.Etale Y.A X.A := h.etale
  let a : X.A →ₐ[Y.A] U.A := { g.algh with commutes' := fun _ => rfl }
  let b : V.A →ₐ[Y.A] U.A :=
    { i.algh with commutes' := DFunLike.congr_fun (congrArg Hom.algh hk) }
  exact ⟨⟨(Algebra.FormallySmooth.liftOfSurjective a b surj ⟨2, sq⟩).restrictScalars K⟩,
    hom_ext (AlgHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply a b surj ⟨2, sq⟩))⟩

end FinEt

section Pushout

abbrev global (X : Space s K) : CommRingCat := .of X.A
def Hom.global (f : X ⟶ Y) : Y.global ⟶ X.global := CommRingCat.ofHom f.algh.toRingHom

lemma global_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).global = g.global ≫ f.global := rfl

lemma global_ext {f g : X ⟶ Y} (h : f.global = g.global) : f = g :=
  hom_ext (AlgHom.ext (ConcreteCategory.congr_hom h))

variable {R S R' S' : CommRingCat.{0}}

lemma finite_pushout {f : R ⟶ S} {g : R ⟶ R'} {p : S ⟶ S'} {q : R' ⟶ S'}
    (P : IsPushout f g p q) (h : f.hom.Finite) : q.hom.Finite :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.finite_isStableUnderBaseChange).of_isPushout P.flip h

lemma etale_pushout {f : R ⟶ S} {g : R ⟶ R'} {p : S ⟶ S'} {q : R' ⟶ S'}
    (P : IsPushout f g p q) (h : f.hom.Etale) : q.hom.Etale :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange).of_isPushout P.flip h

def base (X : Space s K) : CommRingCat.of K ⟶ X.global := CommRingCat.ofHom (algebraMap K X.A)

lemma base_global (f : X ⟶ Y) : Y.base ≫ f.global = X.base :=
  CommRingCat.hom_ext (RingHom.ext f.algh.commutes)

lemma of_global (a : Y.global ⟶ X.global) (ha : Y.base ≫ a = X.base) :
    ∃ f : X ⟶ Y, f.global = a :=
  ⟨⟨{a.hom with commutes' := ConcreteCategory.congr_hom ha}⟩, rfl⟩

lemma of_global_triangle {g : Y ⟶ Z} {f : X ⟶ Z}
    (a : Y.global ⟶ X.global) (ha : g.global ≫ a = f.global) :
    ∃ h : X ⟶ Y, h.global = a :=
  of_global a (by rw [← base_global g, Category.assoc, ha, base_global])

variable [CompleteSpace K] [IsAlgClosed K]

lemma pushout_exists (f : R ⟶ S) (fin : f.hom.Finite) (g : R ⟶ X.global) :
    ∃ (Y : Space s K) (p : S ⟶ Y.global) (q : Y ⟶ X), IsPushout f g p q.global := by
  let B := pushout f g
  let := (X.base ≫ pushout.inr f g).hom.toAlgebra
  let a : X.A →ₐ[K] B := { (pushout.inr f g).hom with commutes' := fun _ => rfl }
  have h := IsPushout.of_hasPushout f g
  exact ⟨.of _ (Free.of_finite X.aff a (finite_pushout h fin)), _, ⟨a⟩, h⟩

/-- For finite extensions, ring base change can be tested
just on affinoids. -/
lemma isPushout {f : R ⟶ S} (fin : f.hom.Finite)
    {g : R ⟶ X.global} {p : S ⟶ Y.global} {q : Y ⟶ X}
    (w : f ≫ p = g ≫ q.global)
    (lift : ∀ {T : Space s K} (a : S ⟶ T.global) (b : T ⟶ X), f ≫ a = g ≫ b.global →
      ∃! l : T ⟶ Y, p ≫ l.global = a ∧ l ≫ q = b) :
    IsPushout f g p q.global := by
  obtain ⟨Z, a, b, P⟩ := pushout_exists f fin g
  obtain ⟨l, pl, lq⟩ := (lift a b P.w).exists
  have ql : q.global ≫ l.global = b.global := congrArg Hom.global lq
  obtain ⟨m, em⟩ := of_global_triangle _ (P.inr_desc _ _ w)
  have am : a ≫ m.global = p := by rw [em, P.inl_desc]
  have bm : b.global ≫ m.global = q.global := by rw [em, P.inr_desc]
  have ml : m ≫ l = 𝟙 Y :=
    (lift p q w).unique
      ⟨by rw [global_comp, ← Category.assoc, pl, am], by rw [Category.assoc, lq];exact global_ext bm⟩
      ⟨rfl, rfl⟩
  let e : Z.global ≅ Y.global :=
    ⟨m.global, l.global, P.hom_ext (by rw [← Category.assoc, am, pl, Category.comp_id])
      (by rw [← Category.assoc, bm, ql, Category.comp_id]), congrArg Hom.global ml⟩
  exact P.of_iso (.refl _) (.refl _) (.refl _) e rfl rfl am bm

lemma global_pushout {f : X ⟶ Y} (fin : f.algh.toRingHom.Finite)
    {g : Z ⟶ Y} {p : T ⟶ X} {q : T ⟶ Z}
    (P : IsPullback p q f g) :
    IsPushout f.global g.global p.global q.global := by
  apply isPushout fin (congrArg Hom.global P.w)
  intro U a b w
  obtain ⟨a, rfl⟩ := of_global_triangle (f := b ≫ g) a w
  have e : a ≫ f = b ≫ g := global_ext w
  exact ⟨P.lift _ _ e, ⟨congrArg Hom.global (P.lift_fst _ _ e), P.lift_snd _ _ e⟩,
    fun _ h => P.hom_ext (by rw [P.lift_fst];exact global_ext h.1) (by rw [P.lift_snd, h.2])⟩

lemma FinEt.pull {f : X ⟶ Y} (h : FinEt f)
    {g : Z ⟶ Y} {p : T ⟶ X} {q : T ⟶ Z}
    (P : IsPullback p q f g) : FinEt q :=
  ⟨finite_pushout (global_pushout h.finite P) h.finite,
    etale_pushout (global_pushout h.finite P) h.etale⟩

end Pushout

namespace Et

lemma iso (f : X ⟶ Y) [IsIso f] : Et f := .finite (.iso f)
lemma id (X : Space s K) : Et (𝟙 X) := iso _

lemma smooth {f : X ⟶ Y} (h : Et f) (s : Y.Smooth) : X.Smooth := by
  induction h with
  | finite h => exact h.smooth s
  | cut h => exact h.smooth s
  | comp _ _ a b => exact a (b s)

variable [CompleteSpace K] [IsAlgClosed K]

lemma pull {f : X ⟶ Y} (h : Et f)
    {g : Z ⟶ Y} {p : T ⟶ X} {q : T ⟶ Z}
    (P : IsPullback p q f g) : Et q := by
  induction h generalizing Z T with
  | finite h => exact .finite (h.pull P)
  | cut h => exact .cut (h.pull P)
  | @comp _ _ _ f f' _ _ a b =>
    have Q := IsPullback.of_hasPullback f' g
    have e := (Category.assoc p f f').trans P.w
    have R := IsPullback.of_bot (by rw [Q.lift_snd];exact P) (Q.lift_fst _ _ e).symm Q
    rw [← Q.lift_snd _ _ e]
    exact (a R).comp (b Q)

lemma cancel {g : Y ⟶ Z} (k : Et g) {f : X ⟶ Y} (h : Et (f ≫ g)) : Et f := by
  induction k with
  | @finite _ _ g k =>
    have P := IsPullback.of_hasPullback g (f ≫ g)
    have e := (Category.id_comp (f ≫ g)).symm
    exact P.lift_fst _ _ e ▸ (finite ((k.pull P).section' (P.lift_snd _ _ e))).comp (h.pull P.flip)
  | @cut _ _ g _ _ k =>
    have := k.mono
    refine h.pull (IsPullback.mk' (Category.id_comp (f ≫ g)) (fun _ _ _ e _ => (cancel_mono _).mp e) ?_)
    exact fun _ a _ e => ⟨a, Category.comp_id _, (cancel_mono g).mp ((Category.assoc ..).trans e)⟩
  | comp _ _ a b => exact a (b (by rw [Category.assoc];exact h))

end Et
end Space

namespace Sm

variable {W X Y Z T : Sm s K}

lemma Et.id (X : Sm s K) : Et (𝟙 X) := Space.Et.id _
lemma Et.iso (f : X ⟶ Y) [IsIso f] : Et f :=
  Space.Et.iso ((forget s K).map f)

lemma Et.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Et f) (hg : Et g) : Et (f ≫ g) :=
  Space.Et.comp hf hg

variable {f : X ⟶ Y} {g : Z ⟶ Y} {p : T ⟶ X} {q : T ⟶ Z}

lemma pullback_of_space (P : IsPullback p.under q.under f.under g.under) :
    IsPullback p q f g :=
  IsPullback.of_map (forget s K) (under_ext P.w) P

variable [CompleteSpace K] [IsAlgClosed K]

lemma Et.cancel {g : Y ⟶ Z} (k : Et g) (h : Et (f ≫ g)) : Et f :=
  Space.Et.cancel k h

lemma Et.exists_pullback (h : Et f) (g : Z ⟶ Y) :
    ∃ (S : Sm s K) (a : S ⟶ X) (b : S ⟶ Z), IsPullback a.under b.under f.under g.under :=
  have P := IsPullback.of_hasPullback f.under g.under
  ⟨⟨_, (Space.Et.pull h P).smooth Z.smooth⟩, ⟨_⟩, ⟨_⟩, P⟩

lemma Et.hasPullback (h : Et f) (g : Z ⟶ Y) : HasPullback f g := by
  obtain ⟨_, _, _, P⟩ := h.exists_pullback g
  exact (pullback_of_space P).hasPullback

lemma Et.hasPullback' (h : Et f) (g : Z ⟶ Y) : HasPullback g f := by
  obtain ⟨_, _, _, P⟩ := h.exists_pullback g
  exact (pullback_of_space P).flip.hasPullback

lemma Et.pullback (h : Et f) (P : IsPullback p q f g) :
    IsPullback p.under q.under f.under g.under := by
  obtain ⟨_, _, _, Q⟩ := h.exists_pullback g
  have R := pullback_of_space Q
  exact Q.of_iso ((forget s K).mapIso (R.isoIsPullback _ _ P)) (.refl _) (.refl _) (.refl _)
    (congrArg Hom.under (R.isoIsPullback_hom_fst _ _ P).symm)
    (congrArg Hom.under (R.isoIsPullback_hom_snd _ _ P).symm) rfl rfl

lemma Et.pull (h : Et f) (P : IsPullback p q f g) : Et q :=
  Space.Et.pull h (h.pullback P)

lemma cut_exists {a b : X.A} (c : IsCoprime a b) :
    ∃ (Y : Sm s K) (f : Y ⟶ X), Space.Cut f.under a b := by
  obtain ⟨Y, f, h⟩ := Space.cut_exists c
  exact ⟨⟨Y, h.smooth X.smooth⟩, ⟨f⟩, h⟩

namespace Cover

def bind (C : Cover X) (D : ∀ i, Cover (C.U i)) : Cover X where
  I := Σ i, (D i).I
  U t := (D t.1).U t.2
  π t := (D t.1).π t.2 ≫ C.π t.1
  et t := ((D t.1).et t.2).comp (C.et t.1)
  surj x := by
    obtain ⟨i, y, rfl⟩ := C.surj x
    obtain ⟨j, z, rfl⟩ := (D i).surj y
    exact ⟨⟨i, j⟩, z, rfl⟩

def id (X : Sm s K) : Cover X where
  I := Unit
  U _ := X
  π _ := 𝟙 _
  et _ := .id _
  surj x := ⟨(), x, rfl⟩

lemma surj_unit (C : Cover X) (x : 𝟙_ (Sm s K) ⟶ X) : ∃ i y, y ≫ C.π i = x := by
  obtain ⟨i, y, e⟩ := C.surj x.under.algh
  exact ⟨i, point y, under_ext (Space.hom_ext e)⟩

instance (C : Cover Y) (f : X ⟶ Y) (i : C.I) : HasPullback (C.π i) f :=
  (C.et i).hasPullback f

instance (C : Cover Y) (f : X ⟶ Y) (i : C.I) : HasPullback f (C.π i) :=
  (C.et i).hasPullback' f

def pull (C : Cover Y) (f : X ⟶ Y) : Cover X where
  I := C.I
  U i := pullback (C.π i) f
  π i := pullback.snd _ _
  et i := (C.et i).pull (.of_hasPullback _ _)
  surj x := by
    obtain ⟨i, y, e⟩ := C.surj_unit (point x ≫ f)
    exact ⟨i, (pullback.lift _ _ e).under.algh,
      congrArg (fun k => k.under.algh) (pullback.lift_snd _ _ e)⟩

def pullMap (C : Cover Y) (f : X ⟶ Y) (i : C.I) :
    (C.pull f).U i ⟶ C.U i := pullback.fst _ _

lemma isPullback (C : Cover Y) (f : X ⟶ Y) (i : C.I) :
    IsPullback (C.pullMap f i) ((C.pull f).π i) (C.π i) f :=
  .of_hasPullback _ _

end Cover

end Sm

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids
