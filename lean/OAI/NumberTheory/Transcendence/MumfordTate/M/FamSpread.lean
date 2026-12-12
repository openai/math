module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCart
public import OAI.NumberTheory.Transcendence.Geo.Limit.Ncf
public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamBaseChange

/-! # Spreading the measuring line and beacon (§M)

We approximate the whole package:

* the line itself, ideal of punctures, and both charts (transition
  spread as an equation of morphisms over Gm);
* finite diagram with labels and `Ncf` conditions;
* closed sets of the beacon and conditions on them.

Then apply over the system of principal localizations of ℤ.
-/

@[expose] public section
noncomputable section
open Filter CategoryTheory AlgebraicGeometry Polynomial

/-! ## Ring elements and polynomials -/

namespace OAI.NumberTheory.Transcendence.Spread.RingTower
universe u
variable {I : Type u} [Preorder I] {c d : I}

@[implicit_reducible] def onScope (R : RingTower (WithTop I)) (c : I) :
    RingTower (Scope c) := R.reindex _ Scope.mono_idx

@[implicit_reducible] def resScope (R : RingTower (Scope c)) (g : c ≤ d) :
    RingTower (Scope d) := R.reindex _ (Scope.mono_up g)

instance [IsDirectedOrder I] (R : RingTower (WithTop I)) [R.Good] : (R.onScope c).Good :=
  have : Nonempty I := ⟨c⟩
  good_of_spec _ ((R.spec.onScope c).limiting)

instance [IsDirectedOrder I] (R : RingTower (Scope c)) [R.Good] (g : c ≤ d) :
    (R.resScope g).Good := good_of_spec _ ((R.spec.resScope g).limiting)

/-- A compatible family of elements. -/
def Seq (R : RingTower I) (a : ∀ i, R.obj i) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j), R.map h (a i) = a j

namespace Seq
variable {R : RingTower I} {a b : ∀ i, R.obj i}

lemma of_bot [OrderBot I] (R : RingTower I) (c : R.obj ⊥) :
    R.Seq (fun _ => R.map bot_le c) := fun _ _ _ => map_map ..

lemma zero : R.Seq 0 := fun _ _ _ => map_zero _
lemma one : R.Seq 1 := fun _ _ _ => map_one _

lemma mul (ha : R.Seq a) (hb : R.Seq b) : R.Seq (fun i => a i * b i) :=
  fun _ _ h => by rw [map_mul, ha h, hb h]

lemma add (ha : R.Seq a) (hb : R.Seq b) : R.Seq (fun i => a i + b i) :=
  fun _ _ h => by rw [map_add, ha h, hb h]

lemma resScope {S : RingTower (Scope c)} {v : ∀ i, S.obj i}
    (hv : S.Seq v) (g : c ≤ d) :
    (S.resScope g).Seq (fun i => v (i.up g)) := fun _ _ h => hv (Scope.mono_up g h)

variable [OrderTop I] [Stages I] [R.Good]

lemma eq (ha : R.Seq a) (hb : R.Seq b) (h : a ⊤ = b ⊤) :
    ∀ᶠ i in stages I, a i = b i := by
  obtain ⟨i, hi⟩ := exists_stage I
  filter_upwards [R.eventually_eq hi ((ha le_top).trans (h.trans (hb le_top).symm))]
  rintro j ⟨g, e⟩
  rwa [ha g, hb g] at e

lemma isCoprime (ha : R.Seq a) (hb : R.Seq b) (h : IsCoprime (a ⊤) (b ⊤)) :
    ∀ᶠ i in stages I, IsCoprime (a i) (b i) := by
  obtain ⟨x, y, he⟩ := h
  obtain ⟨i, hi, ⟨x, rfl⟩, y, rfl⟩ :=
    ((R.eventually_lift x).and (R.eventually_lift y)).exists_stage
  filter_upwards [R.eventually_eq hi (a := x * a i + y * b i) (b := 1)
    (by rw [map_add, map_mul, map_mul, ha le_top, hb le_top, map_one, he])]
  rintro j ⟨g, e⟩
  rw [map_add, map_mul, map_mul, ha g, hb g, map_one] at e
  exact ⟨_, _, e⟩

lemma isUnit (ha : R.Seq a) (h : IsUnit (a ⊤)) :
    ∀ᶠ i in stages I, IsUnit (a i) :=
  (ha.isCoprime zero (isCoprime_zero_right.mpr h)).mono fun _ e => e.isUnit_of_dvd (dvd_zero _)

end Seq

lemma lift_seq [IsDirectedOrder I] (R : RingTower (Scope c)) [R.Good] (x : R.obj ⊤) :
    From c fun d g => Lifts (fun i : Scope d => R.obj (i.up g)) x (R.resScope g).Seq := by
  refine (R.eventually_lift x).from_scope.mono fun d g hd => ?_
  obtain ⟨y, e⟩ := hd ⊥
  exact .intro _ e (Seq.of_bot _ y)

/-- Tower of polynomial rings. -/
@[implicit_reducible] def poly (R : RingTower I) : RingTower I where
  obj i := .of (Polynomial (R.obj i))
  map h := CommRingCat.ofHom (mapRingHom (R.map h).hom)
  map_refl _ := by rw [map_refl]; exact CommRingCat.hom_ext mapRingHom_id
  map_comp h g := by rw [← map_comp R h g]; exact CommRingCat.hom_ext (mapRingHom_comp ..)

lemma poly_cartesian (R : RingTower I) :
    R.poly.spec.Cartesian R.spec (fun i => (A1 (R.obj i)).π) :=
  fun _ _ h => Sp.isPullback_polynomial (R.map h).hom

instance [OrderTop I] [Stages I] (R : RingTower I) [R.Good] : R.poly.Good :=
  good_of_spec _ (@Tower.limiting _ _ _ _ (R.poly_cartesian.good fun _ => .mk))

private lemma fg_sp {A : Type u} [CommRing A] {J : Ideal A} (h : J.FG) :
    (Sp.ideal J).FG := by
  have : IsClosedImmersion (Sp.map (Ideal.Quotient.mk J)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  rw [← Sp.ker_mk, ← Scheme.Hom.fp_iff_fg_ker, Sp.map,
    HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  exact RingHom.finitePresentation_algebraMap.mpr
    (Algebra.FinitePresentation.quotient (R := A) h)

namespace Seq
variable {R : RingTower I}

lemma ideal {a : ∀ i, R.obj i} (ha : R.Seq a) :
    R.spec.IdealSeq (fun i => Sp.ideal (Ideal.span {a i})) where
  fg _ := fg_sp (Submodule.fg_span (Set.finite_singleton _))
  cart _ _ h := by
    change (Sp.ideal _).comap (Sp.map (R.map h).hom) = _
    rw [Sp.comap_ideal, Ideal.map_span, Set.image_singleton, ha h]

lemma seq_X : R.poly.Seq (fun _ => X) := fun _ _ h => map_X (R.map h).hom

variable {p : ∀ i, Polynomial (R.obj i)} (hp : R.poly.Seq p)
include hp

lemma map_poly {i j} (h : i ≤ j) : (p i).map (R.map h).hom = p j := hp h

lemma coeff (n : ℕ) : R.Seq (fun i => (p i).coeff n) :=
  fun _ _ h => by beta_reduce; rw [← hp.map_poly h, coeff_map]

lemma derivative : R.poly.Seq (fun i => derivative (p i)) :=
  fun _ _ h => by beta_reduce; rw [← hp.map_poly h, derivative_map]; rfl

variable [OrderTop I] [Stages I] [R.Good]

lemma separable (h : (p ⊤).Separable) :
    ∀ᶠ i in stages I, (p i).Separable :=
  hp.isCoprime hp.derivative h

lemma natDegree :
    ∀ᶠ i in stages I, (p i).natDegree = (p ⊤).natDegree := by
  obtain ⟨a, ha⟩ := exists_stage I
  have he := (eventually_all_finite (Set.finite_Ioc (p ⊤).natDegree (p a).natDegree)).mpr
    (fun n hn => (hp.coeff n).eq zero (coeff_eq_zero_of_natDegree_lt hn.1))
  filter_upwards [eventually_ge_stages ha, he] with i hi hi'
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rcases le_or_gt n (p a).natDegree with h|h
    · exact hi' n ⟨hn, h⟩
    rw [← hp.map_poly hi, coeff_map, coeff_eq_zero_of_natDegree_lt h, map_zero]
  · rw [← hp.map_poly (le_top (a := i))]; exact natDegree_map_le

lemma leading (h : IsUnit (p ⊤).leadingCoeff) :
    ∀ᶠ i in stages I, IsUnit (p i).leadingCoeff := by
  filter_upwards [hp.natDegree, (hp.coeff (p ⊤).natDegree).isUnit h] with i e hi
  rwa [Polynomial.leadingCoeff, e]

end Seq

def unifA1 (R : RingTower (WithTop I)) (c : I) :
    Unif R.spec (fun i : Scope c => A1 (R.obj i.idx)) where
  fp _ := .mk
  cart h := ⟨_, R.poly_cartesian (Scope.mono_idx h)⟩
  cart_refl _ := R.poly.spec.map_refl _
  cart_comp _ _ := R.poly.spec.map_comp _ _

lemma unifA1_cart (R : RingTower (WithTop I)) {i j : Scope c} (h : i ≤ j) :
    (R.unifA1 c).cart h = A1.cart (R.spec.map (Scope.mono_idx h)) := by
  apply SFT.Cart.ext
  apply A1.hom_ext
  · rw [SFT.Cart.over, SFT.Cart.over]
  · rw [A1.cart_coord, A1.coord, A1.coord]
    change (Sp.map (mapRingHom (R.map (Scope.mono_idx h)).hom)).appTop (Sp.global X) = Sp.global X
    rw [Sp.appTop_map_global]
    exact congrArg Sp.global (map_X _)

def unifGm (R : RingTower (WithTop I)) (c : I) :
    Unif R.spec (fun i : Scope c => Gm (R.obj i.idx)) where
  fp _ := .mk
  cart h := Gm.cart (R.spec.map (Scope.mono_idx h))
  cart_refl i := by
    rw [R.spec.map_refl]
    exact congrArg SFT.Cart.hom (Gm.cart_id (R := R.obj i.idx))
  cart_comp h g := by
    rw [← R.spec.map_comp (Scope.mono_idx h) (Scope.mono_idx g), Gm.cart_comp]
    rfl

end OAI.NumberTheory.Transcendence.Spread.RingTower

namespace OAI.NumberTheory.Transcendence.MumfordTate.M
open Spread
variable {I : Type} [Preorder I] {c d : I}

/-! ## Measuring charts -/

namespace MeasuringChart

section Transition
variable {R : Type} [CommRing R] (S : SchFT R) {D : S.X.IdealSheafData}

def arrow (C : MeasuringChart S.π D) : A1 R ⟶ S := ⟨C.inc, C.over⟩

/-- The inversion compatibility. -/
def Transition {Z : Scheme.{0}} {s : Z ⟶ Sp R} {D : Z.IdealSheafData}
    (C C' : MeasuringChart s D) : Prop :=
  ∀ {A : Type} [CommRing A] (f : R →+* A) (t : Aˣ),
    Sp.map (eval₂RingHom f t) ≫ C.inc = Sp.map (eval₂RingHom f ↑(t⁻¹)) ≫ C'.inc

private def power (R : Type) [CommRing R] (n : ℤ) : Gm R ⟶ A1 R :=
  A1.ofCoord ↑(Gm.coord R ^ n)

private lemma power_eval {A : Type} [CommRing A] (f : R →+* A) (t : Aˣ) (n : ℤ)
    (g : Sp A ⟶ (Gm R).X) (ho : g ≫ (Gm R).π = Sp.map f)
    (hc : g.unitMap (Gm.coord R) = Sp.globalUnit t) :
    g ≫ (power R n).hom = Sp.map (eval₂RingHom f ↑(t ^ n)) := by
  apply A1.hom_ext
  · rw [Category.assoc, SFT.Hom.over, ho, A1.π_eq, ← Sp.map_comp]
    congr 1
    ext; simp
  · rw [Scheme.Hom.comp_appTop_apply, power, A1.ofCoord_coord, ← Scheme.Hom.val_unitMap,
      map_zpow, hc, ← map_zpow, Sp.val_globalUnit, A1.coord, Sp.appTop_map_global]
    simp

private lemma transition_iff {C C' : MeasuringChart S.π D} :
    Transition C C' ↔ power R 1 ≫ C.arrow S = power R (-1) ≫ C'.arrow S := by
  rw [SFT.Hom.ext_iff, SFT.comp_hom, SFT.comp_hom]
  constructor
  · intro h
    let f := LaurentPolynomial.C (R := R)
    let t : (LaurentPolynomial R)ˣ := Sp.globalUnit.symm (Gm.coord R)
    have e (n : ℤ) : (power R n).hom = Sp.map (eval₂RingHom f ↑(t ^ n)) := by
      rw [← Category.id_comp (power R n).hom]
      exact power_eval f t n _ (Category.id_comp _) (Eq.trans (Scheme.Hom.id_unitMap _) (by simp [t]))
    rw [e, e, zpow_one, zpow_neg, zpow_one]
    exact h f t
  · intro h A _ f t
    have e (n : ℤ) := power_eval f t n _ (Gm.lift_π _ (Sp.globalUnit t)) (Gm.lift_coord ..)
    have ep := e 1
    have em := e (-1)
    rw [zpow_one] at ep
    rw [zpow_neg, zpow_one] at em
    rw [← ep, ← em, Category.assoc, Category.assoc]
    exact congrArg _ h

end Transition

variable {R : RingTower (WithTop I)}
    {S : ∀ i : Scope c, SchFT (R.obj i.idx)}
    {D : ∀ i, (S i).X.IdealSheafData}
    {u : Unif R.spec S}
    {C C' : ∀ i, MeasuringChart (S i).π (D i)}

/-- Uniformity of a family of measuring charts. -/
structure Compat (u : Unif R.spec S) (C : ∀ i, MeasuringChart (S i).π (D i)) : Prop where
  arrow : (R.unifA1 c).Hom u (fun i => (C i).arrow (S i))
  d : (R.poly.onScope c).Seq (fun i => (C i).d)

lemma Compat.res (h : Compat u C) (g : c ≤ d) : Compat (u.res g) (fun i => C (i.up g)) :=
  ⟨h.arrow.res g, h.d.resScope g⟩

lemma Compat.cast (h : Compat u C) {i j : Scope c} (g : i ≤ j) :
    (C j).Cast (R.map (Scope.mono_idx g)).hom (u.cart g).hom (C i) :=
  ⟨h.d g, (h.arrow g).eq.symm⟩

private lemma hom_power (n : ℤ) :
    (R.unifGm c).Hom (R.unifA1 c) (fun _ => power _ n) := by
  intro i j g
  rw [RingTower.unifA1_cart, A1.cart_comm_iff]
  unfold power
  rw [A1.ofCoord_coord, A1.ofCoord_coord, ← Scheme.Hom.val_unitMap, map_zpow]
  exact (congrArg (fun t => Units.val (t ^ n)) (Gm.cart_coord _)).symm

variable [Nonempty I] [IsDirectedOrder I] [R.Good]

lemma Compat.transition (h : Compat u C) (h' : Compat u C') (ht : Transition (C ⊤) (C' ⊤)) :
    ∀ᶠ i in stages (Scope c), Transition (C i) (C' i) :=
  (((hom_power 1).comp h.arrow).eq ((hom_power (-1)).comp h'.arrow)
    ((transition_iff _).mp ht)).mono fun i => (transition_iff (S i)).mpr

/-- Lift a chart. -/
lemma lifts (hd : u.tower.IdealSeq D) (A : MeasuringChart (S ⊤).π (D ⊤)) :
    From c fun d g => Lifts
      (fun i : Scope d => MeasuringChart (S (i.up g)).π (D (i.up g)))
      A (Compat (u.res g)) := by
  refine (((R.unifA1 c).spread_hom u (A.arrow _)).and
    ((R.poly.onScope c).lift_seq A.d)).bind ?_
  rintro b g ⟨⟨j, hj⟩, p, hp⟩
  change (R.unifA1 b).Hom (u.res g) j.val at hj
  change (R.onScope b).poly.Seq p.val at hp
  have hd' : (u.res g).tower.IdealSeq (fun i => D (i.up g)) := hd.resScope g
  have he := (hd'.comap hj.cartesian.natural).eventually_eq hp.ideal A.divisor
  have ho := hj.spread @IsOpenImmersion A.openImm
  have hz := (hp.coeff 0).eq .zero A.coeff_zero
  have hu := (hp.coeff 1).eq .one A.coeff_one
  have hs := hp.separable A.sep
  have hl := hp.leading A.leading
  refine (((ho.and he).and (hz.and hu)).and (hs.and hl)).from_scope.mono fun d g' e => ?_
  refine .intro (fun i => {
    inc := (j.val (i.up g')).hom
    d := p.val (i.up g')
    over := (j.val (i.up g')).over
    openImm := (e i).1.1.1
    divisor := (e i).1.1.2
    coeff_zero := (e i).1.2.1
    coeff_one := (e i).1.2.2
    sep := (e i).2.1
    leading := (e i).2.2
  }) rfl ⟨hj.res g', hp.resScope g'⟩

end MeasuringChart

/-! ## Lines -/

variable {R : RingTower (WithTop I)}

namespace LineGeometry

abbrev bundled {A : Type} [CommRing A] (L : LineGeometry A) : SchFT A where
  X := L.S
  π := L.s

/-- Uniformity of a family of measuring lines. -/
structure System (R : RingTower (WithTop I))
    (L : ∀ i : Scope c, LineGeometry (R.obj i.idx)) where
  u : Unif R.spec (fun i => (L i).bundled)
  ideal : u.tower.IdealSeq (fun i => (L i).D)
  aff : MeasuringChart.Compat u (fun i => (L i).aff)
  inv : MeasuringChart.Compat u (fun i => (L i).inv)

variable {L : ∀ i : Scope c, LineGeometry (R.obj i.idx)}

@[implicit_reducible] def System.cart (s : System R L) {i j} (h : i ≤ j) :
    Cart (R.map (Scope.mono_idx h)).hom (L j) (L i) where
  hom := (s.u.cart h).hom
  pb := (s.u.cart h).pb
  comap := s.ideal.cart h
  aff := s.aff.cast h
  inv := s.inv.cast h

@[implicit_reducible] def System.res (s : System R L) (g : c ≤ d) :
    System R (fun i => L (i.up g)) :=
  ⟨s.u.res g, s.ideal.resScope g, s.aff.res g, s.inv.res g⟩

lemma lifts [IsDirectedOrder I] [R.Good] (A : LineGeometry (R.obj ⊤)) (c : I) :
    From c fun d _ => Lifts (fun i : Scope d => LineGeometry (R.obj i.idx)) A
      (fun L => Nonempty (System R L)) := by
  have : Nonempty I := ⟨c⟩
  have : Smooth A.bundled.π := A.base.snc.smooth
  refine (spread_obj_from R.spec A.bundled .mk c).bind ?_
  rintro a _ ⟨S, ⟨u⟩⟩
  refine (Tower.lift_ideal (X := u.tower) (A.base.snc.fg ())).bind ?_
  rintro b g ⟨D, hd⟩
  change (u.res g).tower.IdealSeq D.val at hd
  refine ((MeasuringChart.lifts hd A.aff).and (MeasuringChart.lifts hd A.inv)).bind ?_
  rintro e h ⟨⟨p, hp⟩, q, hq⟩
  let v := (u.res g).res h
  have : (R.spec.onScope e).Good := inferInstance
  have : v.tower.Good := v.cartesian.good v.fp
  have hv : v.tower.IdealSeq (fun i => D.val (i.up h)) := hd.resScope h
  refine (((v.spread @IsProjective A.projective).and
    (v.cartesian.spread_ncfBase v.lfp hv A.base)).and
    (hp.transition hq A.transition)).from_scope.mono fun d k he => ?_
  refine .intro (fun i => {
    S := (S.val (((i.up k).up h).up g)).X
    s := (S.val (((i.up k).up h).up g)).π
    D := D.val ((i.up k).up h)
    aff := p.val (i.up k)
    inv := q.val (i.up k)
    projective := (he i).1.1
    base := (he i).1.2
    transition := (he i).2
  }) rfl ⟨⟨v.res k, hv.resScope k, hp.res k, hq.res k⟩⟩

end LineGeometry

namespace NcfLine

variable {J ι : Type} [SmallCategory J] [Fintype ι]

structure System (R : RingTower (WithTop I))
    (C : ∀ i : Scope c, NcfLine J ι (R.obj i.idx)) where
  line : LineGeometry.System R (fun i => (C i).toLineGeometry)
  diagram : line.u.tower.DiagramSeq (fun i => (C i).F)
  labels (j : J) (l : ι) : (diagram.tower j).IdealSeq (fun i => (C i).V j l)
  same (i k) : (C i).m = (C k).m

variable {C : ∀ i : Scope c, NcfLine J ι (R.obj i.idx)}

@[implicit_reducible] def System.cart (s : System R C) {i k} (h : i ≤ k) :
    Cart (R.map (Scope.mono_idx h)).hom (C k) (C i) where
  toCart := s.line.cart h
  cart := s.diagram.cart h
  m_eq := s.same _ _
  comapV j l := (s.labels j l).cart h

@[implicit_reducible] def System.res (s : System R C) (g : c ≤ d) :
    System R (fun i => C (i.up g)) where
  line := s.line.res g
  diagram := s.diagram.resScope g
  labels j l := (s.labels j l).resScope g
  same _ _ := s.same _ _

lemma lifts [Finite J] [∀ j k : J, Finite (j ⟶ k)] [IsDirectedOrder I] [R.Good]
    (A : NcfLine J ι (R.obj ⊤)) (c : I) :
    From c fun d _ => Lifts (fun i : Scope d => NcfLine J ι (R.obj i.idx)) A
      (fun L => Nonempty (System R L)) := by
  have : Nonempty I := ⟨c⟩
  refine (A.toLineGeometry.lifts (R := R) c).bind ?_
  rintro b _ ⟨L, ⟨s⟩⟩
  refine (s.u.cartesian.lift_ncfDiagram s.u.lfp s.ideal A.ncf).mono ?_
  rintro d g ⟨F, ⟨u, hv⟩, hn⟩
  refine .intro (fun i => {
    toLineGeometry := L.val (i.up g)
    F := (F.val i).F
    m := A.m
    V := (F.val i).V
    ncf := hn i
  }) rfl ⟨⟨s.res g, u, hv, fun _ _ => rfl⟩⟩

lemma cast_affine_hom {A B : Type} [CommRing A] [CommRing B]
    {Z : NcfLine J ι A} {Y : NcfLine J ι B} {f g : A →+* B} (a : Cart f Y Z)
    (e : f = g) (j : J) :
    ((a.cast e).affine.app j).hom = (a.affine.app j).hom := by cases e; rfl

namespace System
variable (s : System R C)

lemma cart_refl (i : Scope c) :
    s.cart (le_refl i) = (Cart.id _).cast (by rw [R.map_refl]; rfl) :=
  Cart.ext (s.line.u.cart_refl _) (s.diagram.cart_refl i)

lemma cart_comp {i k l} (h : i ≤ k) (g : k ≤ l) :
    s.cart (h.trans g) = ((s.cart g).comp (s.cart h)).cast
      (congrArg CommRingCat.Hom.hom (R.map_comp _ _)) :=
  Cart.ext (s.line.u.cart_comp h g).symm (fun j => (s.diagram.cart_comp h g j).symm)

/-- Uniform diagram over the first chart. -/
def affine : (R.poly.spec.onScope c).DiagramSeq (fun i => (C i).affine) where
  fp i j := MorphismProperty.of_isPullback ((C i).affineCart.app j).pb (s.diagram.fp i j)
  cart h := (s.cart h).affine
  cart_refl i j := by
    rw [s.cart_refl, cast_affine_hom, Cart.affine, Cart.id_chart]; rfl
  cart_comp h g j := by rw [s.cart_comp h g, cast_affine_hom, Cart.comp_affine_hom]

end System
end NcfLine
end OAI.NumberTheory.Transcendence.MumfordTate.M

/-! ## Beacons -/

namespace OAI.NumberTheory.Transcendence.Spread.Tower
universe u
variable {I : Type u} [Preorder I] {c : I}

lemma logic_bot {Y : Tower I} [OrderBot I] {Z : Set (Y.obj ⊥)} (hz : Topology.IsConstructible Z) :
    Y.Logic (fun _ x => Y.map bot_le x ∈ Z) where
  constructible _ := (Y.map bot_le).isConstructible_preimage hz
  cart _ _ g x := by rw [← Scheme.Hom.comp_apply, map_comp]

/-- Spread a closed set with quasi-compact complement. -/
lemma lift_closed [IsDirectedOrder I] (Y : Tower (Scope c)) [Y.Good]
    {Z : Set (Y.obj ⊤)} (hz : IsClosed Z) (hc : IsCompact Zᶜ) :
    From c fun d g =>
      Lifts (fun i : Scope d => Set (Y.obj (i.up g))) Z
        (fun W => (Y.resScope g).Logic (fun i x => x ∈ W i) ∧ ∀ i, IsClosed (W i)) := by
  refine (Y.descends_open ⟨Zᶜ, hz.isOpen_compl⟩ hc).from_scope.mono fun d g hd => ?_
  let T := Y.resScope g
  obtain ⟨U, hu, e⟩ := hd ⊥
  let V : (T.obj ⊥).Opens := U
  refine .intro (fun i => T.map (bot_le (a := i)) ⁻¹' (V : Set (T.obj ⊥))ᶜ) ?_
    ⟨logic_bot (Y := T) (Z := (V : Set (T.obj ⊥))ᶜ) ((hu.isConstructible U.isOpen).compl),
      fun i => V.isOpen.isClosed_compl.preimage (T.map (bot_le (a := i))).continuous⟩
  change (↑(Y.map le_top ⁻¹ᵁ U) : Set (Y.obj ⊤))ᶜ = _
  rw [e]
  exact compl_compl Z

end OAI.NumberTheory.Transcendence.Spread.Tower

namespace OAI.NumberTheory.Transcendence.MumfordTate.M
open Spread Spread.Tower

variable {I : Type} [Preorder I] {c : I}
    {α ι : Type} [Fintype ι] {r : ℕ}

namespace Beacon

section
variable {R : RingTower I}
    {F : ∀ i, Cube α ⥤ SchFT (Polynomial (R.obj i))}
    (u : R.poly.spec.DiagramSeq F)
    [OrderTop I] [Stages I] [R.Good]

lemma logic_zeroFiber (j) :
    (u.tower j).Logic (fun i x => x ∈ zeroFiber ((F i).obj j)) := by
  refine (((RingTower.Seq.seq_X (R := R)).ideal.logic_support).preimage
    (u.cartesian j).natural).congr fun i x => ?_
  rw [Sp.mem_support_ideal, Ideal.span_singleton_le_iff_mem]
  rfl

lemma descends_of_faces [Finite α] (b : Beacon (F ⊤) r)
    (W : ∀ i, Fin (r+2) → Set ((F i).obj Cube.empty).X)
    (he : W ⊤ = b.face)
    (hw : ∀ k, (u.tower Cube.empty).Logic (fun i x => x ∈ W i k))
    (hc : ∀ i k, IsClosed (W i k)) :
    ∀ᶠ i in stages I, ∃ b' : Beacon (F i) r,
      ∀ k, (u.tower Cube.empty).map le_top ⁻¹' b'.face k = b.face k := by
  have hz := logic_zeroFiber u Cube.empty
  filter_upwards [
    (hz.imp (Logic.some hw)).eventually (by rw [he]; exact b.cover),
    (hz.imp (Logic.some fun k => (hw k).not)).eventually (by rw [he]; exact b.separated),
    eventually_all.mpr (fun a =>
      ((logic_zeroFiber u (.one a)).imp ((hw 0).preimage
        (u.cartesian_map (Cube.stop (.one a))).natural)).eventually
          (by rw [he]; exact fun _ hx => b.boundary a hx))]
    with i h₁ h₂ h₃
  refine ⟨⟨W i, hc i, h₁, h₂, fun a x => h₃ a x⟩, fun k => ?_⟩
  rw [← he]
  exact Set.ext ((hw k).cart le_top)

end

lemma descends [IsDirectedOrder I] [Finite α]
    {R : RingTower (Scope c)} [R.Good]
    {F : ∀ i, Cube α ⥤ SchFT (Polynomial (R.obj i))}
    (u : R.poly.spec.DiagramSeq F)
    (b : Beacon (F ⊤) r) (hc : ∀ k, IsCompact (b.face k)ᶜ) :
    ∀ᶠ i in stages (Scope c), ∃ b' : Beacon (F i) r,
      ∀ k, (u.tower Cube.empty).map le_top ⁻¹' b'.face k = b.face k := by
  obtain ⟨d, g, h⟩ := (From.all fun k =>
    (u.tower Cube.empty).lift_closed (b.closed k) (hc k)).exists
  unfold Lifts at h
  choose W hw using h
  exact (Scope.eventually_iff_up g).mpr
    (descends_of_faces (R := R.resScope g) (u.resScope g) b (fun i k => (W k).val i) rfl
      (fun k => (hw k).1) (fun i k => (hw k).2 i))

end Beacon

namespace NcfLine

variable [IsDirectedOrder I] [Finite α] {R : RingTower (WithTop I)} [R.Good]

lemma System.descends_beacon {C : ∀ i : Scope c, NcfLine (Cube α) ι (R.obj i.idx)}
    (s : System R C) (b : (C ⊤).Beacon r) (hc : ∀ k, IsCompact (b.face k)ᶜ) :
    ∀ᶠ i in stages (Scope c), ∃ b' : (C i).Beacon r, (s.cart le_top).beacon b' = b := by
  filter_upwards [M.Beacon.descends (R := R.onScope c) s.affine b hc]
  rintro i ⟨b', h⟩
  exact ⟨b', M.Beacon.ext (funext h)⟩

lemma spread_beacon [Nonempty I]
    (A : NcfLine (Cube α) ι (R.obj ⊤))
    (b : A.Beacon r) (hc : ∀ k, IsCompact (b.face k)ᶜ) :
    ∃ (i : I) (B : NcfLine (Cube α) ι (R.obj ↑i)) (b' : B.Beacon r)
      (a : Cart (R.map le_top).hom A B), a.beacon b' = b := by
  have : Finite (Cube α) := Finite.of_injective _ Opposite.unop_injective
  obtain ⟨d, _, L, ⟨s⟩⟩ := (lifts A Classical.ofNonempty).exists
  obtain ⟨j, hj, h⟩ := (s.descends_beacon b hc).exists_stage
  obtain ⟨i, hi, rfl⟩ := Scope.exists_of hj
  exact ⟨i, _, _, _, h.choose_spec⟩

end NcfLine

private lemma compact_rat (Y : SchFT ℚ[X]) (Z : Set Y.X) : IsCompact Z :=
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have : AlgebraicGeometry.IsNoetherian Y.X := .mk
  TopologicalSpace.NoetherianSpace.isCompact _

private lemma away_exists (n : ℤ) :
    ∀ alg : Algebra ℤ (Localization.Away n),
      @IsLocalization.Away ℤ _ n (Localization.Away n) _ alg := by
  have h (R : Type) [CommRing R] (x : R) :
      ∃ alg : Algebra R (Localization.Away x), @IsLocalization.Away R _ x _ _ alg :=
    ⟨inferInstance, inferInstance⟩
  obtain ⟨alg, ha⟩ := h ℤ n
  intro alg'
  rwa [Subsingleton.elim alg' alg]

theorem BeaconSpread.assemblyStep : BeaconSpread where
  spread A b := by
    obtain ⟨i, B, b', a, e⟩ := NcfLine.spread_beacon (R := RingTower.factorial ℤ ℚ) A b
      (fun _ => compact_rat (A.affine.obj Cube.empty) _)
    refine ⟨↑i.factorial, Nat.cast_ne_zero.mpr i.factorial_ne_zero,
      Localization.Away (i.factorial : ℤ), inferInstance, ?_, _, B, b', a, e⟩
    exact away_exists _ _

end OAI.NumberTheory.Transcendence.MumfordTate.M
