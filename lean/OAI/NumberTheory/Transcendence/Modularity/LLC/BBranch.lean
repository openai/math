module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BWhole
public import OAI.NumberTheory.Transcendence.Modularity.CNL.Spec
import OAI.NumberTheory.Transcendence.Deep.Et.Integral
import OAI.NumberTheory.Transcendence.Geo.Point.Aff

import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Formal chart at infinity

Pull the modular curve back to the power series ring over the
unramified trait, via 1/j. We show this is normal (using an
auxiliary result on power series base change) and extract access
to the local algebra at any cusp.
-/

open CategoryTheory AlgebraicGeometry IsLocalRing

open scoped TensorProduct

section
open PowerSeries

variable {R : Type*} [CommRing R]


public lemma HenselianLocalRing.of_surjective [IsLocalRing R] {S : Type*} [CommRing S]
    [HenselianLocalRing S] (f : R →+* S) (hf : Function.Surjective f)
    (h : HenselianRing R (RingHom.ker f)) :
    HenselianLocalRing R := by
  have : IsLocalHom f := .of_surjective f hf
  refine ⟨fun p hp a ha hu => ?_⟩
  obtain ⟨b,hb,he⟩ := HenselianLocalRing.is_henselian (p.map f) (hp.map _) (f a)
    (by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply,
      ← Ideal.mem_comap, maximalIdeal_comap]; exact ha)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]; exact hu.map _)
  obtain ⟨b,rfl⟩ := hf b
  rw [← map_sub, ← Ideal.mem_comap, maximalIdeal_comap] at he
  rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hb
  have hu' : IsUnit (p.derivative.eval b) := by
    rw [← isUnit_map_iff (residue R), ← Polynomial.eval₂_at_apply,
      sub_eq_zero.mp (by rw [← map_sub, residue_eq_zero_iff]; exact he : residue R b - residue R a = 0),
      Polynomial.eval₂_at_apply]
    exact hu.map _
  obtain ⟨c,hc,hc'⟩ := h.is_henselian p hp b hb (hu'.map _)
  refine ⟨c,hc,?_⟩
  rw [← sub_add_sub_cancel c b a]
  refine add_mem ?_ he
  rw [← maximalIdeal_comap f, Ideal.mem_comap, RingHom.mem_ker.mp hc']
  exact zero_mem _


public lemma PowerSeries.henselian [HenselianLocalRing R] :
    HenselianLocalRing (PowerSeries R) := by
  apply HenselianLocalRing.of_surjective (constantCoeff (R := R)) (fun x => ⟨C x, by simp⟩)
  rw [show RingHom.ker (constantCoeff (R := R)) = Ideal.span {X} by
    ext; rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]]
  infer_instance

end

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

namespace CNL

set_option backward.isDefEq.respectTransparency false in
lemma normalAtPoints_of_open {A : Type} [CommRing A]
    {Y : Scheme} (i : Sp A ⟶ Y) [IsOpenImmersion i]
    (h : ∀ y, IsDomain (Y.Os y) ∧ IsIntegrallyClosed (Y.Os y)) :
    NormalAtPoints A := by
  intro p
  let := ((Sp A).ptOs p).toRingHom.toAlgebra
  have : IsLocalization.AtPrime ((Sp A).Os p) p.asIdeal := Sp.isLocalization_ptOs _
  let e : Y.Os (i p) ≃+* Localization.AtPrime p.asIdeal :=
    (RingEquiv.ofBijective (i.mapOs p) (ConcreteCategory.bijective_of_isIso (i.stalkMap p))).trans
      (IsLocalization.algEquiv p.asIdeal.primeCompl ((Sp A).Os p) _).toRingEquiv
  obtain ⟨_,_⟩ := h (i p)
  exact ⟨e.symm.injective.isDomain _, .of_equiv e⟩

end CNL

open Limits

private lemma aff_pull {R : Type} [CommRing R] {X Y : Scheme}
    (f : X ⟶ Y) [IsAffineHom f] (g : Sp R ⟶ Y) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (u : Sp A ⟶ X),
      IsPullback u (Sp.map (algebraMap R A)) f g := by
  let j := (pullback f g).isoSpec.inv
  refine ⟨_,_,(Sp.pre (j ≫ pullback.snd f g)).toAlgebra,j ≫ pullback.fst f g,?_⟩
  change IsPullback _ (Sp.map (Sp.pre _)) _ _
  rw [Sp.map_pre]
  apply (IsPullback.of_hasPullback f g).of_iso (pullback f g).isoSpec (.refl _) (.refl _) (.refl _) <;>
    simp [j]

private lemma finite_flat {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {X Y : Scheme} {f : X ⟶ Y} [IsFinite f] [Flat f]
    {g : Sp R ⟶ Y} {u : Sp A ⟶ X}
    (h : IsPullback u (Sp.map (algebraMap R A)) f g) :
    Module.Finite R A ∧ Module.Flat R A :=
  ⟨RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp
      (MorphismProperty.of_isPullback (P := @IsFinite) h inferInstance)),
    RingHom.flat_algebraMap_iff.mp ((HasRingHomProperty.Spec_iff (P := @Flat)).mp
      (MorphismProperty.of_isPullback (P := @Flat) h inferInstance))⟩

namespace LLC.Cusp

open Arith.Local CNL

variable {q : Nat.Primes} {m : Lvl}

/-- Formal chart base, parameter X = 1/j. -/
public abbrev PS (q : Nat.Primes) := PowerSeries (UR q)

open ProjectiveLine

private lemma inv_series (q : Nat.Primes) :
    Sp.map (algebraMap (Polynomial (UR q)) (PS q)) ≫
        ofPoly (UR q) 1 ≫ map (toZ (Sp (UR q))) =
      (POne.inv PowerSeries.X).hom := by
  suffices (ofPoly (UR q) 1 ≫ map (toZ (Sp (UR q)))).pt
      (Sp.pt (algebraMap (Polynomial (UR q)) (PS q))) =
        POne.inv PowerSeries.X from congrArg Scheme.pt.hom this
  rw [Scheme.pt.pt_comp, ofPoly_pt, map_pt_mkPt, POne.inv, mkPt_inj]
  exact ⟨Subsingleton.elim .., by simp; exact Polynomial.coe_X⟩

private lemma chart [NormalPowerSeries] (hm : Safe q m) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (PS q) A) (u : Sp A ⟶ X m),
      IsPullback u (Sp.map (algebraMap (PS q) A)) (jm m)
        (POne.inv PowerSeries.X).hom ∧ NormalAtPoints A := by
  obtain ⟨R,_,_,i,h⟩ := aff_pull (lineBase (UR q) (jm m)) (ofPoly (UR q) 1)
  have : IsOpenImmersion i :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip inferInstance
  have hn := normalAtPoints_of_open i ((baseUR q).normal hm)
  obtain ⟨_,_⟩ := finite_flat h
  have sq := h.paste_horiz (isPullback_lineBase (UR q) (jm m)).flip
  have sq' := (Sp.pb_tensor (Polynomial (UR q)) (PS q) R).flip.paste_horiz sq
  rw [inv_series] at sq'
  exact ⟨_,_,_,_,sq', NormalPowerSeries.normal (UR q) hn⟩

@[expose] public section

def red (q : Nat.Primes) : PS q →+* kBar q :=
  (algebraMap (UR q) (kBar q)).comp PowerSeries.constantCoeff

@[simp] lemma red_C (a : UR q) : red q (PowerSeries.C a) = algebraMap _ _ a := by
  simp [red]

@[simp] lemma red_X (q : Nat.Primes) : red q PowerSeries.X = 0 := by simp [red]

lemma surjective_red (q : Nat.Primes) : Function.Surjective (red q) := by
  intro b
  obtain ⟨a,rfl⟩ := surjective_UR_kBar q b
  exact ⟨_, red_C a⟩

/-- An affine chart (possibly partial) over the series base. -/
structure Chart (m : Lvl) (q : Nat.Primes) (A : Type) [CommRing A] [Algebra (PS q) A] where
  pt : (X m).pt A
  jp : (jm m).pt pt = POne.inv (algebraMap (PS q) A PowerSeries.X)
  ext {T : Type} [CommRing T] {f g : A →+* T} :
    f.comp (algebraMap (PS q) A) = g.comp (algebraMap (PS q) A) →
    pt.map f = pt.map g → f = g

/-- The branch at x. -/
structure Branch (x : (X m).pt (kBar q)) (B : Type) [CommRing B] [Algebra (PS q) B]
    extends Chart m q B where
  r : B →+* kBar q
  r_comp : r.comp (algebraMap (PS q) B) = red q
  map_r : pt.map r = x
  lift {T : Type} [CommRing T] (ρ : T →+* kBar q) [IsLocalHom ρ]
    (σ : PS q →+* T) (hσ : ρ.comp σ = red q)
    (y : (X m).pt T) (hj : (jm m).pt y = POne.inv (σ PowerSeries.X))
    (hρ : y.map ρ = x) :
    ∃ f : B →+* T, f.comp (algebraMap (PS q) B) = σ ∧ pt.map f = y

end

private lemma global [NormalPowerSeries] (hm : Safe q m) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (PS q) A)
      (_ : Module.Finite (PS q) A) (_ : Module.Flat (PS q) A)
      (_ : NormalAtPoints A) (c : Chart m q A),
      ∀ {T : Type} [CommRing T] (σ : PS q →+* T)
        (y : (X m).pt T) (_ : (jm m).pt y = POne.inv (σ PowerSeries.X)),
        ∃ f : A →+* T, f.comp (algebraMap (PS q) A) = σ ∧ c.pt.map f = y := by
  obtain ⟨A,_,_,u,h,hn⟩ := chart hm
  obtain ⟨_,_⟩ := finite_flat h
  refine ⟨A,_,_,‹_›,‹_›,hn,⟨⟨u⟩,?_,?_⟩,?_⟩
  · rw [← POne.inv_map]; exact Scheme.pt.ext h.w
  · intro T _ f g he hx
    rw [← Sp.pre_map f, ← Sp.pre_map g]
    refine congrArg _ (h.hom_ext (congrArg Scheme.pt.hom hx) ?_)
    rw [← Sp.map_comp, ← Sp.map_comp, he]
  · intro T _ σ y hj
    rw [← POne.inv_map] at hj
    let a := h.lift y.hom (Sp.map σ) (congrArg Scheme.pt.hom hj)
    refine ⟨Sp.pre a,?_,Scheme.pt.ext ?_⟩
    · apply Function.LeftInverse.injective (g := Sp.pre) Sp.pre_map
      rw [Sp.map_comp, Sp.map_pre]; exact h.lift_snd ..
    · rw [Scheme.pt.hom_map, Sp.map_pre]
      exact h.lift_fst ..

private lemma lift_loc {A B T : Type} [CommRing A] [CommRing B] [CommRing T] [Algebra A B]
    {M : Submonoid A} [IsLocalization M B]
    {f : A →+* T} (h : ∀ s : M, IsUnit (f s)) :
    ∃ g : B →+* T, g.comp (algebraMap A B) = f :=
  ⟨IsLocalization.lift h,RingHom.ext (IsLocalization.lift_eq h)⟩

private lemma local_branch {x : (X m).pt (kBar q)}
    {A B : Type} [CommRing A] [Algebra (PS q) A]
    [CommRing B] [Algebra (PS q) B] [Algebra A B] [IsScalarTower (PS q) A B]
    (c : Chart m q A)
    (hc : ∀ {T : Type} [CommRing T] (σ : PS q →+* T)
        (y : (X m).pt T) (_ : (jm m).pt y = POne.inv (σ PowerSeries.X)),
        ∃ f : A →+* T, f.comp (algebraMap (PS q) A) = σ ∧ c.pt.map f = y)
    (r : A →+* kBar q) (hr : r.comp (algebraMap (PS q) A) = red q)
    (hr' : c.pt.map r = x) [(RingHom.ker r).IsPrime]
    [IsLocalization.AtPrime B (RingHom.ker r)]
    (hj : Function.Surjective (algebraMap A B)) :
    Nonempty (Branch x B) := by
  let p := RingHom.ker r
  let j := algebraMap A B
  change Function.Surjective j at hj
  have jt : j.comp (algebraMap (PS q) A) = algebraMap (PS q) B :=
    (IsScalarTower.algebraMap_eq ..).symm
  have hu : ∀ t : p.primeCompl, IsUnit (r t) := fun t => isUnit_iff_ne_zero.mpr t.property
  obtain ⟨r',he⟩ : ∃ r' : B →+* kBar q, r'.comp j = r :=
    lift_loc hu
  refine ⟨⟨⟨c.pt.map j,?_,?_⟩,r',?_,?_,?_⟩⟩
  · rw [← jt]
    rw [Scheme.pt.pt_map,c.jp,POne.inv_map,RingHom.comp_apply]
  · intro T _ f g he hx
    have : f.comp j = g.comp j := c.ext
      (by rw [RingHom.comp_assoc,jt,RingHom.comp_assoc,jt,he])
      (by rw [← Scheme.pt.map_map,← Scheme.pt.map_map,hx])
    ext b
    obtain ⟨a,rfl⟩ := hj b
    exact DFunLike.congr_fun this a
  · rw [← jt, ← RingHom.comp_assoc, he, hr]
  · exact (Scheme.pt.map_map ..).trans (by rw [he,hr'])
  · intro T _ ρ _ σ hσ y hj hρ
    obtain ⟨f,hf,hf'⟩ := hc σ y hj
    have hf'' : ρ.comp f = r := c.ext
      (by rw [RingHom.comp_assoc,hf,hσ,hr]) (by rw [← Scheme.pt.map_map,hf',hρ,hr'])
    have hue : ∀ t : p.primeCompl, IsUnit (f t) := fun t =>
      (isUnit_map_iff ρ _).mp (show IsUnit ((ρ.comp f) t) by rw [hf'']; exact hu t)
    obtain ⟨g,he'⟩ : ∃ g : B →+* T, g.comp j = f :=
      lift_loc hue
    refine ⟨g, ?_,?_⟩
    · rw [← jt, ← RingHom.comp_assoc, he',hf]
    · exact (Scheme.pt.map_map ..).trans (by rw [he',hf'])

public theorem branch [NormalPowerSeries] (hm : Safe q m) {x : (X m).pt (kBar q)}
    (hx : x.support ∉ Y m) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (PS q) B)
      (_ : Module.Finite (PS q) B) (_ : Module.Flat (PS q) B)
      (_ : IsDomain B) (_ : IsIntegrallyClosed B) (_ : IsLocalRing B),
      Nonempty (Branch x B) := by
  obtain ⟨A,_,_,_,_,hn,c,hc⟩ := global hm
  obtain ⟨r,hr,hr'⟩ := hc (red q) x (by rw [red_X]; exact (POne.support_not_mem _).mp hx)
  let p := RingHom.ker r
  have hs : Function.Surjective r :=
    Function.Surjective.of_comp (g := algebraMap (PS q) A)
      (show Function.Surjective (r.comp (algebraMap (PS q) A)) from hr.symm ▸ surjective_red q)
  have : p.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hs
  let B := Localization.AtPrime p
  have : HenselianLocalRing (PS q) := PowerSeries.henselian
  let j := algebraMap A B
  have hj : Function.Surjective j := Hensel.localization_surjective (PS q) p B
  obtain ⟨_,_⟩ := hn ⟨p,inferInstance⟩
  refine ⟨B,_,_,Module.Finite.of_surjective
      (IsScalarTower.toAlgHom (PS q) A B).toLinearMap hj,
      Module.Flat.trans _ A _, ‹_›,‹_›,inferInstance,?_⟩
  exact local_branch c hc r hr hr' hj

/-! ### Low-order jets of the branch -/

section
open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

public lemma eval_exists_nil (f : R →+* S) {x : S} (hx : IsNilpotent x) :
    ∃ g : PowerSeries R →+* S, g.comp C = f ∧ g PowerSeries.X = x := by
  let := f.toAlgebra
  let h : HasSubst (C x : PowerSeries S) := by
    change IsNilpotent (constantCoeff (C x))
    simpa using hx
  let g : PowerSeries R →ₐ[R] S := (constantCoeffAlgHom ..).comp (substAlgHom h)
  refine ⟨g.toRingHom, RingHom.ext (fun r => g.commutes r),?_⟩
  simp [g]
  rw [substAlgHom_X]
  rfl

public lemma map_of_X_zero (f : PowerSeries R →+* S) (hf : f PowerSeries.X = 0) (x) :
    f x = f (C (constantCoeff x)) := by
  rw [← sub_eq_zero, ← map_sub]
  exact zero_dvd_iff.mp (hf ▸ map_dvd f (X_dvd_iff.mpr (by simp)))

end

public section

variable {x : (X m).pt (kBar q)}
variable {B : Type} [CommRing B] [Algebra (PS q) B]

@[expose]
def base (q : Nat.Primes) (B : Type) [CommRing B] [Algebra (PS q) B] :
    UR q →+* B :=
  (algebraMap (PS q) B).comp PowerSeries.C

namespace Branch

variable (b : Branch x B)

lemma r_base : b.r.comp (base q B) = algebraMap _ _ := by
  rw [base, ← RingHom.comp_assoc, b.r_comp]
  exact RingHom.ext (red_C (q := q))

instance [IsLocalRing B] : IsLocalHom b.r :=
  IsLocalHom.of_surjective _ (Function.Surjective.of_comp (g := (base q B))
    (show Function.Surjective (b.r.comp _) by rw [r_base]; exact surjective_UR_kBar q))

include b
lemma jx : (jm m).pt x = POne.inv 0 := by
  have h := congrArg (Scheme.pt.map · b.r) b.jp
  rwa [← Scheme.pt.pt_map,b.map_r,POne.inv_map,
    ← RingHom.comp_apply,b.r_comp,red_X] at h

lemma lift_nil {T : Type} [CommRing T] [IsLocalRing T] (ρ : T →+* kBar q)
    [IsLocalHom ρ] (hn : ∀ t, ρ t = 0 → IsNilpotent t)
    (i : UR q →+* T) (hi : ρ.comp i = algebraMap _ _)
    (y : (X m).pt T) (hy : y.map ρ = x) :
    ∃ f : B →+* T, f.comp (base q B) = i ∧ b.pt.map f = y := by
  have hj := b.jx
  rw [← hy, Scheme.pt.pt_map] at hj
  rcases POne.cases ((jm m).pt y) with ⟨j,h⟩|⟨z,h⟩
  · simp [h] at hj
  rw [h, POne.inv_map, POne.inv_inj] at hj
  obtain ⟨σ,hσ,e⟩ := eval_exists_nil i (hn _ hj)
  have hc : ρ.comp σ = red q := by
    refine RingHom.ext fun w => ?_
    rw [map_of_X_zero (ρ.comp σ) (by rw [RingHom.comp_apply,e,hj]) w,
      ← RingHom.comp_apply, RingHom.comp_assoc, hσ, hi]
    rfl
  obtain ⟨f,hf,hf'⟩ := b.lift ρ σ hc y (e.symm ▸ h) hy
  exact ⟨f,by rw [base, ← RingHom.comp_assoc, hf,hσ],hf'⟩

lemma wlift {T : Type} [CommRing T] [IsLocalRing T] (ρ : T →+* kBar q)
    [IsLocalHom ρ] (hn : ∀ t, ρ t = 0 → IsNilpotent t)
    (y : (whole q m).pt T) (hy : y.map ρ = Fiber.point x (algebraMap (UR q) _)) :
    ∃ f : B →+* T, (Fiber.point b.pt (base q B)).map f = y := by
  have hx : ((Fiber.fst _ _).pt y).map ρ = x := by
    rw [← Scheme.pt.pt_map,hy,Fiber.fst_point]
  have hi : ρ.comp ((Fiber.snd _ _).pt y).toRingHom = algebraMap _ _ := by
    rw [← Sp.toRingHom_map, ← Scheme.pt.pt_map,hy,Fiber.snd_point,Sp.toRingHom_pt]
  obtain ⟨f,hf,hf'⟩ := b.lift_nil ρ hn _ hi _ hx
  exact ⟨f,by rw [Fiber.point_map,hf,hf']; apply Fiber.pt_ext <;> simp⟩

lemma wr : (Fiber.point b.pt (base q B)).map b.r =
    Fiber.point x (algebraMap (UR q) _) := by
  rw [Fiber.point_map,b.map_r,b.r_base]

end Branch

end

private lemma formal {W : Scheme.{0}} (p : W) {B k : Type} [CommRing B] [IsLocalRing B]
    [Field k] (b : W.pt B) (r : B →+* k) [IsLocalHom r] (x : W.pt k) (hx : x.support = p)
    (hb : b.map r = x)
    (hl : ∀ {T : Type} [CommRing T] [IsLocalRing T] (ρ : T →+* k)
      [IsLocalHom ρ] (_ : ∀ t, ρ t = 0 → IsNilpotent t)
      (y : W.pt T) (_ : y.map ρ = x), ∃ f : B →+* T, b.map f = y)
    {n : ℕ} (hn : n ≠ 0) :
    ∃ f : B →+* (W.Os p ⧸ maximalIdeal (W.Os p) ^ n), Function.Surjective f ∧
      b.map f = (W.ptOs p).map (Ideal.Quotient.mk _) := by
  let I := maximalIdeal (W.Os p) ^ n
  have hi : I ≤ maximalIdeal _ := Ideal.pow_le_self hn
  have hz (a) : x.evalOs' p hx a = 0 ↔ a ∈ maximalIdeal _ := by
    change _ ↔ ¬ IsUnit a
    rw [← isUnit_map_iff (x.evalOs' p hx), isUnit_iff_ne_zero, not_not]
  let ρ := Ideal.Quotient.lift I (x.evalOs' p hx) fun a ha => (hz a).mpr (hi ha)
  have : IsLocalRing (W.Os p ⧸ I) :=
    quotient_of_ne_top I (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hi)
  have : IsLocalHom ρ := by
    constructor
    intro t
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
    exact fun h => ((isUnit_map_iff (x.evalOs' p hx) a).mp h).map _
  have nil (t) (h : ρ t = 0) : IsNilpotent t := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
    refine ⟨n,?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ((hz a).mp h) _)
  obtain ⟨f,hf⟩ := hl ρ nil ((W.ptOs p).map (Ideal.Quotient.mk I))
    (by rw [Scheme.pt.map_map]; exact x.ptOs_map_evalOs' p hx)
  have hs : b.support = p := by rw [← b.support_map r,hb,hx]
  have he : f.comp (b.evalOs' p hs) = Ideal.Quotient.mk I :=
    Scheme.ptOs_map_injective p (by rw [← Scheme.pt.map_map,b.ptOs_map_evalOs',hf])
  exact ⟨f, fun t => by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
    exact ⟨_,RingHom.congr_fun he a⟩, hf⟩

public theorem Branch.jet {x : (X m).pt (kBar q)} {B : Type} [CommRing B] [Algebra (PS q) B]
    [IsLocalRing B] (b : Branch x B) {n : ℕ} (hn : n ≠ 0) :
    let W := whole q m
    let p := wholePt x
    ∃ f : B →+* (W.Os p ⧸ maximalIdeal (W.Os p) ^ n), Function.Surjective f ∧
      (Fiber.point b.pt (base q B)).map f = (W.ptOs p).map (Ideal.Quotient.mk _) :=
  formal _ _ b.r _ (wholePt_eq _).symm b.wr b.wlift hn

end LLC.Cusp
end OAI.NumberTheory.Transcendence.Modularity
