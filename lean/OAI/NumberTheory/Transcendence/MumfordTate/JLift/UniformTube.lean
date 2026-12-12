module

import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformEdge
public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Deep.PBC.Spec
public import OAI.NumberTheory.Transcendence.Geo.Point.Rational

/-!
# Tube cohomology, with an endomorphism

Here, generic means base change to Spec ℚ. We mostly work with ordinary
cohomology of generic fibers of schemes — often of strict localizations,
the “tube” groups — equipped with actions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform
open CategoryTheory Limits AlgebraicGeometry
open Function (Bijective)

variable {X Y Z : Scheme.{0}}

abbrev Gen (X : Scheme.{0}) := X ⨯ Sp ℚ

namespace Gen

def j (X : Scheme.{0}) : Gen X ⟶ X := prod.fst

def map (f : X ⟶ Y) : Gen X ⟶ Gen Y := prod.map f (𝟙 _)

instance : Mono (j X) := ⟨fun _ _ h => prod.hom_ext h (Subsingleton.elim ..)⟩

instance : IsAffineHom (j X) := by
  have sq : IsPullback prod.snd (j X) (terminal.from _) (terminal.from X) :=
    .mk' (Subsingleton.elim ..) (fun _ _ _ h e => prod.hom_ext e h)
      (fun _ a b _ => ⟨prod.lift b a, prod.lift_snd .., prod.lift_fst ..⟩)
  exact MorphismProperty.of_isPullback (P := @IsAffineHom) sq inferInstance

@[reassoc (attr := simp)]
lemma map_j (f : X ⟶ Y) : map f ≫ j Y = j X ≫ f := prod.map_fst ..

@[simp] lemma map_id : map (𝟙 X) = 𝟙 _ := by
  rw [← cancel_mono (j X)]
  simp

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ≫ map g := by
  rw [← cancel_mono (j Z)]
  simp

lemma pb (f : X ⟶ Y) : IsPullback (map f) (j X) (j Y) f := by
  refine .mk' (map_j f) (fun _ _ _ _ e => (cancel_mono _).mp e) ?_
  intro T a b e
  exact ⟨prod.lift b (a ≫ prod.snd), by
    rw [← cancel_mono (j Y), Category.assoc, map_j, e, ← Category.assoc]
    exact congrArg (· ≫ f) (prod.lift_fst ..), prod.lift_fst ..⟩

instance (f : X ⟶ Y) [IsIso f] : IsIso (map f) :=
  ⟨map (inv f), by simp [← map_comp]⟩

end Gen

abbrev H (n : ℕ) (i : ℤ) (X : Scheme.{0}) := Et.cohom (ZMod n) (Gen X) i

def pull (n : ℕ) (i : ℤ) (f : X ⟶ Y) : H n i Y →+ H n i X :=
  (Et.pull (ZMod n) (Gen.map f)).H i

def Good (n : ℕ) (i : ℤ) (k : ℕ) (s : X ⟶ X) : Prop :=
  Killed (pull n i s) k

variable {n : ℕ} {i : ℤ} {k : ℕ}

lemma pull_id (x : H n i X) : pull n i (𝟙 X) x = x := by simp [pull]

lemma pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : H n i Z) :
    pull n i (f ≫ g) x = pull n i f (pull n i g x) := by simp [pull, Gen.map_comp]

lemma pull_bij (f : X ⟶ Y) [IsIso f] : Bijective (pull n i f) :=
  (Function.bijective_iff_has_inverse).mpr
    ⟨pull n i (inv f), fun _ => by simp [← pull_comp, pull_id],
      fun _ => by simp [← pull_comp, pull_id]⟩

variable {s : X ⟶ X} {t : Y ⟶ Y} {f : X ⟶ Y}

lemma pull_comm (e : s ≫ f = f ≫ t) (x : H n i Y) :
    pull n i f (pull n i t x) = pull n i s (pull n i f x) := by
  rw [← pull_comp, ← pull_comp, e]

lemma good_iff (e : s ≫ f = f ≫ t) (h : Bijective (pull n i f)) :
    Good n i k s ↔ Good n i k t :=
  ⟨fun h' => Killed.of_injective h' _ h.1 (pull_comm e),
   fun h' => Killed.of_surjective h' _ h.2 (pull_comm e)⟩

lemma Good.mono {l} (h : Good n i k s) (e : k ≤ l) : Good n i l s := Killed.mono h e

def At (n : ℕ) (i : ℤ) (k : ℕ) (s : X ⟶ X) (x : X.GeomPt) : Prop :=
  ∀ hx : x.push s = x, Good n i k (x.mapLocTo s x hx)

variable {x : X.GeomPt} {y : Y.GeomPt}

lemma At.mono {l} (h : At n i k s x) (e : k ≤ l) : At n i l s x :=
  fun hx => (h hx).mono e

lemma fixed (e : s ≫ f = f ≫ t) (hx : x.push s = x) (h : x.push f = y) :
    y.push t = y := by
  subst y
  rw [← OverPoint.push_comp, ← e, OverPoint.push_comp, hx]

lemma loc_comm (e : s ≫ f = f ≫ t) (h : x.push f = y)
    (hx : x.push s = x) (hy : y.push t = y) :
    x.mapLocTo s x hx ≫ x.mapLocTo f y h = x.mapLocTo f y h ≫ y.mapLocTo t y hy := by
  rw [OverPoint.mapLocTo_comp, OverPoint.mapLocTo_comp]
  congr 1

lemma mapLoc_bij [StrictUniqueLift f] (h : x.push f = y) :
    Bijective (pull n i (x.mapLocTo f y h)) := by
  subst y
  exact pull_bij (x.mapLoc f)

lemma at_iff [StrictUniqueLift f] (e : s ≫ f = f ≫ t) (h : x.push f = y)
    (hx : x.push s = x) :
    At n i k s x ↔ At n i k t y :=
  have a := good_iff (k := k) (n := n) (i := i)
    (loc_comm e h hx (fixed e hx h)) (mapLoc_bij h)
  ⟨fun g _ => a.mp (g hx), fun g _ => a.mpr (g _)⟩

namespace Near

open CxSh
open EtSite (map)

section
variable {P Q R : Site} {A : CxSh P} {B : CxSh Q} {C : CxSh R} {p : P.pt} {q : Q.pt} {r : R.pt}

lemma at_comp (a : A.Arrow B) (b : B.Arrow C) (h : b.base r = q) (e : a.base q = p) :
    (b.appAt h).comp (a.appAt e) =
      (b.comp a).appAt (show a.base (b.base r) = p by rwa [h]) := by
  subst p q; rfl

lemma at_bij {a : A.Arrow B} (ha : a.Qiso) (e : a.base q = p) (i) :
    Bijective ((a.appAt e).H i) := by
  subst p; exact ha q i

end

variable (n)

abbrev M (X : Scheme.{0}) := Et.coeff (ZMod n) (Gen X)

abbrev N (X : Scheme.{0}) := (map (Gen.j X)).Rpush (M n X)

def mPull (f : X ⟶ Y) : (M n Y).Arrow (M n X) :=
  .const (map (Gen.map f)) (.id _)

def res (f : X ⟶ Y) : (N n Y).Arrow (N n X) :=
  (mPull n f).Rpush _ _ _ (EtSite.cart (Gen.pb f))

set_option backward.isDefEq.respectTransparency false in
lemma res_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    res n (f ≫ g) = (res n f).comp (res n g) := by
  unfold res
  rw [Arrow.Rpush_comp]
  refine Arrow.Rpush_congr ?_ (EtSite.map_comp ..) _ _
  unfold mPull
  rw [Gen.map_comp, EtSite.map_comp]
  rfl

abbrev edge (i) (x : X.GeomPt) :=
  ((map (Gen.j X)).toStalk (M n X) x).H i

def stalk (i) (f : X ⟶ Y) {x : X.GeomPt} {y : Y.GeomPt} (h : x.push f = y) :
    ((N n Y).stalk y).H i →+ ((N n X).stalk x).H i :=
  ((res n f).appAt h).H i

lemma edge_stalk (i) (f : X ⟶ Y) (h : x.push f = y) (u) :
    edge n i x (pull n i f u) = stalk n i f h (edge n i y u) := by
  have := congrArg (fun a => a.H i)
    ((mPull n f).toStalkAt (EtSite.cart (Gen.pb f)) h)
  rw [Cx.Hom.comp_H, Cx.Hom.comp_H] at this
  exact (DFunLike.congr_fun this u).symm

set_option backward.isDefEq.respectTransparency false in
lemma stalk_comm (i) (e : s ≫ f = f ≫ t) (h : x.push f = y)
    (hx : x.push s = x) (hy : y.push t = y) (u) :
    stalk n i f h (stalk n i t hy u) = stalk n i s hx (stalk n i f h u) := by
  unfold stalk
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← Cx.Hom.comp_H, at_comp, at_comp]
  have eq : (res n f).comp (res n t) = (res n s).comp (res n f) := by
    rw [← res_comp, ← res_comp, e]
  congr 4

section
variable [EtLocalBC.{0}]

lemma stalk_bij (i) [StrictUniqueLift f] (h : x.push f = y) :
    Bijective (stalk n i f h) :=
  at_bij ((EtLocalBC.bc (Gen.pb f) (Et.coeff_isGE _ _ |>.boundedBelow)).arrow
    (mPull n f) rfl (fun _ _ => Function.bijective_id)) h i

variable {n}

lemma at_stalk (h : x.push s = x) :
    At n i k s x ↔ Killed (stalk n i s h) k := by
  let t := x.mapLocTo s x h
  have ht : x.locPt.push t = x.locPt := x.push_mapLocTo ..
  have e : t ≫ x.locMap = x.locMap ≫ s := x.mapLocTo_locMap ..
  have f : Bijective (edge n i x.locPt) :=
    (map _).toStalk_qiso _ x.strict_loc.etCenter i
  have g := stalk_bij n i x.push_locPt
  have p := edge_stalk n i t ht
  have q := stalk_comm n i e x.push_locPt ht h
  exact ⟨fun z => ((Killed.of_surjective (z h) _ f.2 p).of_injective _ g.1 q),
    fun z _ => ((z.of_surjective _ g.2 q).of_injective _ f.1 p)⟩

lemma edge_zero (u) (x : X.GeomPt) (h : pull n i x.locMap u = 0) :
    edge n i x u = 0 := by
  apply (stalk_bij n i x.push_locPt).1
  rw [← edge_stalk, h, map_zero, map_zero]

end

abbrev special (d : Y ⟶ X) := (map d).pullCx (N n X)
abbrev cut (d : Y ⟶ X) := (map d).pullCxArrow (N n X)

lemma endo_exists (d : Y ⟶ X) (h : d ≫ s = d) :
    ∃ u : (special n d).Hom (special n d),
      u.arrow.comp (cut n d) = (cut n d).comp (res n s) := by
  have e : ((cut n d).comp (res n s)).base = map d := by
    change (map s).comp (map d) = _
    rw [← EtSite.map_comp, h]
  generalize (cut n d).comp (res n s) = a at *
  rcases a with ⟨g,b,hb⟩
  change g = _ at e
  subst g
  exact ⟨⟨b,hb⟩, Arrow.ext (Geom.comp_id _) (fun _ => by rfl)⟩

abbrev leray (d : Y ⟶ X) :=
  (cut n d).rg.comp ((map (Gen.j X)).leray (M n X))

variable {n} {d : Y ⟶ X} {u : (special n d).Hom (special n d)}
variable (hu : u.arrow.comp (cut n d) = (cut n d).comp (res n s))

include hu in
lemma leray_comm (i) (x) :
    (leray n d).H i (pull n i s x) = u.rg.H i ((leray n d).H i x) := by
  change (leray n d).H i ((mPull n s).rg.H i x) = _
  apply Cx_comm
  unfold leray
  rw [Cx.Hom.comp_assoc, ← (mPull n s).leray (EtSite.cart (Gen.pb s))]
  change (cut n d).rg.comp ((res n s).rg.comp _) = _
  rw [← Cx.Hom.comp_assoc, ← Arrow.rg_comp, ← hu, Arrow.rg_comp, Hom.rg_arrow,
    Cx.Hom.comp_assoc]

include hu in
lemma at_cut [EtLocalBC.{0}] (h : d ≫ s = d) (p : Y.GeomPt) (i) (k) :
    At n i k s (p.push d) ↔ Killed ((u.app p).H i) k := by
  have hp : (p.push d).push s = p.push d := by rw [← OverPoint.push_comp, h]
  have e : u.app p = (res n s).appAt hp := by
    calc u.app p
      _ = (u.arrow.comp (cut n d)).appAt (show _ = p.push d from rfl) := rfl
      _ = ((cut n d).comp (res n s)).appAt hp := by congr 1
      _ = _ := (at_comp _ _ rfl hp).symm.trans (Cx.Hom.id_comp _)
  rw [at_stalk hp, e]
  rfl

lemma leray_eval_zero (p : Y.GeomPt) (x) (h : edge n i (p.push d) x = 0) :
    ((special n d).god.globalEval p).H i ((leray n d).H i x) = 0 := by
  have h₂ := (cut n d).god.globalEval p
  rw [leray, Cx.Hom.comp_H, AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H]
  change (((special n d).god.globalEval p).comp (cut n d).god.global).H i _ = _
  rw [h₂, Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  have z : ((N n X).god.globalEval ((cut n d).god.base.pt p)).H i
      (((map (Gen.j X)).leray (M n X)).H i x) = 0 := by
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, Geom.globalEval_leray,
      Cx.Hom.comp_H, AddMonoidHom.comp_apply]
    exact (congrArg _ h).trans (map_zero _)
  rw [z, map_zero]

lemma special_ge : (special n d).IsGE 0 :=
  fun p => ((Et.coeff_isGE (ZMod n) (Gen X)).Rpush (map _)) ((map d) p)

end Near

open Near

/-- Proper-fiber configuration. The application will be to a strict localization
and its geometric special fiber. -/
structure Fiber (s : X ⟶ X) (d : Y ⟶ X) : Prop where
  pb : ∃ (T S : Scheme) (f : X ⟶ T) (g : Y ⟶ S) (u : S ⟶ T) (q : S),
    IsProper f ∧ IsPullback d g f u ∧ IsStrictCenter q ∧ IsStrictCenter (u q)
  eq : d ≫ s = d

namespace Fiber

variable [EtProperBaseChange.{1}] {d : Y ⟶ X} [NeZero n]

lemma qiso (hf : Fiber s d) : (leray n d).Qiso := by
  obtain ⟨T,S,f,g,u,q,hf',sq,hq,hq'⟩ := hf.pb
  have b : (M n X).IsGE 0 := Et.coeff_isGE _ _
  have k : (M n X).KilledBy n := .of_scalar
  exact Cx.Hom.Qiso.comp
    (EtProperBaseChange.compare sq hq' hq rfl (b.Rpush _ |>.boundedBelow)
      ((k.Rpush _).isTorsion (NeZero.pos _)))
    (Geom.leray_qiso _ b.boundedBelow)

variable [EtLocalBC.{0}]
variable {r : ℕ}

/-- The joint kernel to tube cohomology over points in the fiber is
killed under a lower-degree stalk hypothesis. -/
lemma joint_kernel (hf : Fiber s d)
    (h : ∀ j : ℕ, j < r → ∀ p : Y.GeomPt, At n j k s (p.push d)) (x)
    (hx : ∀ p : Y.GeomPt, pull n r (p.push d).locMap x = 0) :
    tdif (pull n r s) (r*k) x = 0 := by
  obtain ⟨u,hu⟩ := endo_exists n d hf.eq
  apply (hf.qiso (n := n) r).1
  rw [tdif_nat _ (leray_comm hu _), map_zero]
  exact Edge.edge special_ge
    (fun j hj p => (at_cut hu hf.eq p j k).mp (h j hj p))
    _ (fun p => leray_eval_zero p x (edge_zero x _ (hx p)))

lemma good (hf : Fiber s d)
    (h : ∀ j : ℕ, j ≤ r → ∀ p : Y.GeomPt, At n j k s (p.push d)) :
    Good n r (k + r*k) s := by
  intro x
  rw [tdif_add]
  apply hf.joint_kernel (fun j hj => h j hj.le)
  intro p
  have e : (p.push d).push s = p.push d := by rw [← OverPoint.push_comp, hf.eq]
  rw [tdif_nat _ (pull_comm ((p.push d).mapLocTo_locMap s _ e))]
  exact h _ le_rfl p e _

/-- Conversely, all-but-one stalk control plus global control. -/
lemma exceptional [EtIntegralBC.{1}] (hf : Fiber s d)
    (ι : Z ⟶ Y) [IsClosedImmersion ι] (q : Z.GeomPt) (hq : IsStrictCenter q.center)
    (h : ∀ j : ℕ, j < r → ∀ p : Y.GeomPt, At n j k s (p.push d))
    {l m : ℕ} (hg : Good n r l s)
    (hoff : ∀ p : Y.GeomPt, p.center ∉ Set.range ι → At n r m s (p.push d)) :
    At n r (m + (r*k + l)) s ((q.push ι).push d) := by
  obtain ⟨u,hu⟩ := endo_exists n d hf.eq
  exact (at_cut hu hf.eq _ _ _).mpr (Edge.exceptional ι q hq special_ge
    (fun j hj p => (at_cut hu hf.eq p j k).mp (h j hj p))
    (Killed.of_surjective hg _ (hf.qiso r).2 (leray_comm hu _))
    (fun p hp => (at_cut hu hf.eq p r m).mp (hoff p hp)))

end Fiber

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform
