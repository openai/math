module
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.RingTheory.Etale.StandardEtale
public import OAI.RingTheory.HenselianPair.Lifting

/-!
# Smooth lifting on the restriction of an étale neighbourhood

Core algebraic lemma for interpolation: to extend a smooth solution on a closed
subscheme, one gets to take an étale neighbourhood in any larger affine ambient!
See `extend` for the precise statement.

* `IsHood`: functor-of-points description of affine étale neighbourhood; unique
  lifting, including on Henselian thickenings (`IsHood.hens`).
* Proof of `extend`: standard Henselization argument here done from scratch plus
  PeriodRelations's general Henselian-pairs API.
  - Form the filtered colimit H over all neighbourhoods (in small representatives).
  - It's Henselian: monic root problems descend from H to some stage, where they're
    solved by standard étale extensions with control on invertibility (invert derivative
    AND difference quotient, to force uniqueness on closed). These extensions are
    themselves neighbourhoods, so yield solutions in H. (`unitH`: applying this trick to
    x(x+c) does double duty for unit lifting.)
  - Consequently also Henselian on the restriction to any closed affine
    (persistence under integral extensions). Lift the point there by smoothness,
    and descend back out to some stage by finite presentation.
-/

universe u
noncomputable section
open CategoryTheory Limits
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Pullback.Hood

variable {A B C D : CommRingCat.{u}} {I : Ideal A}

@[expose] public section

/-- ISO over the closed. -/
def IsThin (I : Ideal A) (f : A ⟶ B) : Prop :=
  ∀ ⦃C⦄ (x : A ⟶ C), I ≤ RingHom.ker x.hom → ∃! y : B ⟶ C, f ≫ y = x

structure IsHood (I : Ideal A) (f : A ⟶ B) : Prop where
  thin : IsThin I f
  etale : f.hom.Etale

abbrev quot (I : Ideal A) : A ⟶ CommRingCat.of (A ⧸ I) :=
  CommRingCat.ofHom (Ideal.Quotient.mk I)

lemma ker_quot (I : Ideal A) : RingHom.ker (quot I).hom = I := Ideal.mk_ker

lemma map_ker (f : A ⟶ B) (g : B ⟶ C) :
    I.map f.hom ≤ RingHom.ker g.hom ↔ I ≤ RingHom.ker (f ≫ g).hom :=
  Ideal.map_le_iff_le_comap

lemma le_ker_comp (f : A ⟶ B) (g : B ⟶ C) :
    RingHom.ker f.hom ≤ RingHom.ker (f ≫ g).hom := by
  intro x (hx : f.hom x = 0)
  change g.hom (f.hom x) = 0
  rw [hx, map_zero]

lemma exists_quot {f : A ⟶ B} (h : I ≤ RingHom.ker f.hom) :
    ∃ g, quot I ≫ g = f :=
  ⟨CommRingCat.ofHom (Ideal.Quotient.lift I f.hom (fun _ hx => h hx)), rfl⟩

variable {f : A ⟶ B} {g : B ⟶ C}

namespace IsThin

def sectionMap (h : IsThin I f) : B ⟶ CommRingCat.of (A ⧸ I) :=
  (h (quot I) (ker_quot I).ge).exists.choose

@[reassoc]
lemma sectionMap_eq (h : IsThin I f) : f ≫ h.sectionMap = quot I :=
  (h (quot I) (ker_quot I).ge).exists.choose_spec

lemma ker (h : IsThin I f) : RingHom.ker h.sectionMap.hom = I.map f.hom := by
  refine le_antisymm ?_ ((map_ker ..).mpr (by rw [h.sectionMap_eq, ker_quot]))
  let q := quot (I.map f.hom)
  have hq : I ≤ RingHom.ker (f ≫ q).hom := (map_ker ..).mp (ker_quot _).ge
  obtain ⟨k, hk⟩ := exists_quot hq
  have e : h.sectionMap ≫ k = q :=
    (h _ hq).unique (by rw [h.sectionMap_eq_assoc, hk]) rfl
  exact (le_ker_comp _ k).trans (by rw [e, ker_quot])

lemma baseChange {i : A ⟶ C} {j : B ⟶ D} {f' : C ⟶ D}
    (h : IsThin I f) (e : IsPushout f i j f') : IsThin (I.map i.hom) f' := by
  intro E x hx
  obtain ⟨y, hy, uy⟩ := h _ ((map_ker ..).mp hx)
  refine ⟨e.desc _ _ hy, e.inr_desc .., fun z (hz : f' ≫ z = x) =>
    e.hom_ext ?_ (hz.trans (e.inr_desc ..).symm)⟩
  rw [e.inl_desc]
  exact uy _ (by dsimp only; rw [e.w_assoc, hz])

end IsThin

namespace IsHood

lemma baseChange {i : A ⟶ C} {j : B ⟶ D} {f' : C ⟶ D}
    (h : IsHood I f) (e : IsPushout f i j f') : IsHood (I.map i.hom) f' := by
  refine ⟨h.thin.baseChange e, ?_⟩
  have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    (RingHom.Etale.isStableUnderBaseChange.{u})
  exact MorphismProperty.IsStableUnderCobaseChange.of_isPushout
    (P := RingHom.toMorphismProperty RingHom.Etale) e.flip h.etale

lemma iso (I : Ideal A) (f : A ⟶ B) [IsIso f] : IsHood I f :=
  ⟨fun _ x _ => ⟨inv f ≫ x, by simp, fun _ h => (cancel_epi f).mp (by simpa using h)⟩,
    .of_bijective (ConcreteCategory.bijective_of_isIso f)⟩

lemma comp (hf : IsHood I f) (hg : IsHood (I.map f.hom) g) : IsHood I (f ≫ g) := by
  refine ⟨?_, RingHom.Etale.stableUnderComposition _ _ hf.etale hg.etale⟩
  intro D x hx
  obtain ⟨y, hy, uy⟩ := hf.thin _ hx
  obtain ⟨z, hz, uz⟩ := hg.thin y ((map_ker ..).mpr (hy.symm ▸ hx))
  exact ⟨z, by dsimp only; rw [Category.assoc, hz, hy], fun w hw =>
    uz w (uy _ ((Category.assoc ..).symm.trans hw))⟩

lemma of_comp (hf : IsHood I f) (h : IsHood I (f ≫ g)) : IsHood (I.map f.hom) g := by
  constructor
  · intro D x hx
    have hh := (map_ker ..).mp hx
    obtain ⟨z, hz, uz⟩ := h.thin _ hh
    rw [Category.assoc] at hz
    exact ⟨z, (hf.thin _ hh).unique hz rfl, fun w (hw : g ≫ w = x) =>
      uz w (by dsimp only; rw [Category.assoc, hw])⟩
  · have h1 := hf.etale
    have h2 : (g.hom.comp f.hom).Etale := h.etale
    algebraize [f.hom, g.hom, g.hom.comp f.hom]
    exact Algebra.Etale.of_restrictScalars A B C

end IsHood

end

def reprObj (A : CommRingCat.{u}) (t : FGAlgCatSkeleton A) : Under A :=
  Under.mk (CommRingCat.ofHom (algebraMap A (FGAlgCatSkeleton.eval A t).obj))

abbrev Shape (I : Ideal A) :=
  InducedCategory (Under A) (fun t : {t // IsHood I (reprObj A t).hom} => reprObj A t.val)

abbrev sys (I : Ideal A) : Shape I ⥤ Under A := inducedFunctor _

abbrev leg (t : Shape I) := ((sys I).obj t).hom

lemma hood (t : Shape I) : IsHood I (leg t) := Subtype.property t

lemma append {f : A ⟶ B} (hf : IsHood I f) :
    ∃ (t : Shape I) (y : B ⟶ ((sys I).obj t).right), f ≫ y = leg t := by
  have h : f.hom.FiniteType := RingHom.FiniteType.of_finitePresentation
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp hf.etale).2.2
  obtain ⟨t, e, he⟩ := RingHom.FiniteType.exists_smallRepr A h
  let i : (reprObj A t).right ≅ B := e.toCommRingCatIso
  have eq : f ≫ i.inv = (reprObj A t).hom :=
    (Iso.comp_inv_eq i).mpr (by ext1; exact he)
  exact ⟨⟨t, eq ▸ hf.comp (IsHood.iso _ i.inv)⟩, i.inv, eq⟩

lemma coeq {b : A ⟶ B} {c : A ⟶ C} (hb : IsHood I b) (hc : IsHood I c)
    {f g : B ⟶ C} (hf : b ≫ f = c) (hg : b ≫ g = c) :
    ∃ (D : _) (k : C ⟶ D), IsHood I (c ≫ k) ∧ f ≫ k = g ≫ k := by
  let u : pushout b c ⟶ C := pushout.desc f (𝟙 C) (by simpa using hf)
  let v : pushout b c ⟶ C := pushout.desc g (𝟙 C) (by simpa using hg)
  let a := c ≫ pushout.inr b c
  have ha : IsHood I a := hc.comp (hb.baseChange (IsPushout.of_hasPushout b c))
  have hu : a ≫ u = c := by simp [a, u, pushout.inr_desc]
  have hv : a ≫ v = c := by simp [a, v, pushout.inr_desc]
  let e := IsPushout.of_hasPushout u v
  have h := (ha.of_comp (g := v) (by rwa [hv])).baseChange e.flip
  rw [Ideal.map_map, ← CommRingCat.hom_comp, hu] at h
  refine ⟨_, _, hc.comp h, ?_⟩
  have eq1 := congrArg (pushout.inr b c ≫ ·) e.w
  have eq2 := congrArg (pushout.inl b c ≫ ·) e.w
  dsimp only [u, v] at eq1 eq2
  rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, Category.id_comp, Category.id_comp] at eq1
  rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, ← eq1] at eq2
  exact eq2

def arrow {s t : Shape I} (u : ((sys I).obj s).right ⟶ ((sys I).obj t).right)
    (h : leg s ≫ u = leg t) : s ⟶ t :=
  InducedCategory.homMk (Under.homMk u h)

instance (I : Ideal A) : IsFiltered (Shape I) where
  nonempty := let ⟨t, _⟩ := append (IsHood.iso I (𝟙 A)); ⟨t⟩
  cocone_objs s t := by
    have e := IsPushout.of_hasPushout (leg s) (leg t)
    obtain ⟨r, k, hk⟩ := append ((hood t).comp ((hood s).baseChange e))
    rw [Category.assoc] at hk
    refine ⟨r, arrow (pushout.inl _ _ ≫ k) ?_, arrow _ hk, trivial⟩
    rw [e.w_assoc]; exact hk
  cocone_maps {s t} f g := by
    obtain ⟨D, k, hk, eq⟩ := coeq (hood s) (hood t)
      (Under.w ((sys I).map f)) (Under.w ((sys I).map g))
    obtain ⟨r, l, hl⟩ := append hk
    rw [Category.assoc] at hl
    refine ⟨r, arrow _ hl, ?_⟩
    apply (sys I).map_injective
    ext1
    exact (reassoc_of% eq) l

abbrev alg (I : Ideal A) : Under A := colimit (sys I)
abbrev H (I : Ideal A) := (alg I).right
abbrev φ (I : Ideal A) : A ⟶ H I := (alg I).hom

abbrev inc (t : Shape I) : ((sys I).obj t).right ⟶ H I :=
  (colimit.ι (sys I) t).right

lemma thin (I : Ideal A) : IsThin I (φ I) := by
  intro B x hx
  have aux (t : Shape I) (f g : (sys I).obj t ⟶ Under.mk x) : f = g := by
    ext1
    exact ((hood t).thin x hx).unique (Under.w f) (Under.w g)
  let c : Cocone (sys I) := {
    pt := Under.mk x
    ι := {
      app := fun t => Under.homMk _ (((hood t).thin x hx).exists.choose_spec)
      naturality := fun t _ _ => aux t .. } }
  let g : alg I ⟶ Under.mk x := colimit.desc _ c
  refine ⟨g.right, Under.w g, fun f hf => ?_⟩
  have eq : Under.homMk f hf = g :=
    colimit.hom_ext (fun t => aux t ..)
  exact congrArg Under.Hom.right eq

/-- Any further hood over a stage already has points in H. -/
lemma into (t : Shape I) {u : ((sys I).obj t).right ⟶ B}
    (h : IsHood (I.map (leg t).hom) u) :
    ∃ y : B ⟶ H I, u ≫ y = inc t := by
  obtain ⟨s, k, hk⟩ := append ((hood t).comp h)
  rw [Category.assoc] at hk
  refine ⟨k ≫ inc s, ?_⟩
  rw [← Category.assoc]
  exact congrArg Under.Hom.right (colimit.w (sys I) (arrow _ hk))

lemma from_stage (x : H I) : ∃ t y, (inc (I := I) t).hom y = x :=
  Types.jointly_surjective_of_isColimit (isColimitOfPreserves (forget CommRingCat)
    (isColimitOfPreserves (Under.forget A) (colimit.isColimit (sys I)))) x

lemma from_stage_fin (s : Finset (H I)) :
    ∃ t, (s : Set (H I)) ⊆ Set.range (inc (I := I) t).hom := by
  classical
  choose t y hy using from_stage (I := I)
  obtain ⟨u, hu⟩ := IsFiltered.sup_objs_exists (s.image t)
  refine ⟨u, fun x hx => ?_⟩
  obtain ⟨f⟩ := hu (Finset.mem_image_of_mem t hx)
  have e : ((sys I).map f).right ≫ inc u = inc (t x) :=
    congrArg Under.Hom.right (colimit.w (sys I) f)
  exact ⟨_, (congr($(e).hom (y x))).trans (hy x)⟩

section Root
open Polynomial

/-- Solve centred monic when every further hood has points. -/
lemma solve (b : A ⟶ B)
    (into : ∀ {Y} (u : A ⟶ Y), IsHood I u → ∃ v, u ≫ v = b)
    (p : A[X]) (hm : p.Monic)
    (cond : ∀ {T} (r : A ⟶ T), I ≤ RingHom.ker r.hom →
      r.hom (p.coeff 0) = 0 ∧ IsUnit (r.hom (p.coeff 1))) :
    ∃ x, (p.map b.hom).eval x = 0 ∧ IsUnit ((p.map b.hom).divX.eval x) := by
  let P : StandardEtalePair A :=
    ⟨p, hm, derivative p * p.divX, p.divX, 0, 1, by simp⟩
  let u : A ⟶ CommRingCat.of P.Ring := CommRingCat.ofHom (algebraMap _ _)
  have val {T : Type u} [CommRing T] [Algebra A T] (f : P.Ring →ₐ[A] T) :
      aeval (f P.X) p = 0 ∧ IsUnit (aeval (f P.X) p.divX) := by
    obtain ⟨h0, hv⟩ := P.hasMap_X.map f
    change IsUnit (aeval _ (derivative p * _)) at hv
    rw [map_mul] at hv
    exact ⟨h0, isUnit_of_dvd_unit (dvd_mul_left ..) hv⟩
  have hh : IsHood I u := by
    refine ⟨?_, RingHom.etale_algebraMap.mpr inferInstance⟩
    intro T r hr
    let := r.hom.toAlgebra
    obtain ⟨hz, hu⟩ : algebraMap A T (p.coeff 0) = 0 ∧
      IsUnit (algebraMap A T (p.coeff 1)) := cond _ hr
    have at0 (q : A[X]) : aeval (0 : T) q = algebraMap A T (q.coeff 0) := by
      rw [← map_zero (algebraMap A T), coeff_zero_eq_eval_zero]
      exact eval₂_at_apply _ _
    have hm : P.HasMap (0 : T) := by
      refine ⟨(at0 p).trans hz, ?_⟩
      change IsUnit (aeval _ (derivative p * _))
      rw [map_mul, at0, at0, coeff_divX, coeff_derivative, Nat.cast_zero, zero_add,
        zero_add, mul_one]
      exact hu.mul hu
    let l := P.lift (0 : T) hm
    refine ⟨CommRingCat.ofHom l.toRingHom, ?_, fun y hy => ?_⟩
    · change u ≫ _ = r
      ext x
      exact l.commutes x
    · let f : P.Ring →ₐ[A] T := ⟨y.hom, fun x => congr($(hy).hom x)⟩
      obtain ⟨h0, hv⟩ := val f
      have e := congrArg (aeval (f P.X)) (X_mul_divX_add p)
      rw [map_add, map_mul, aeval_X, aeval_C, hz, add_zero, h0] at e
      have q := P.hom_ext ((hv.mul_left_eq_zero.mp e).trans (P.lift_X _ hm).symm)
      exact congrArg (fun h => CommRingCat.ofHom h.toRingHom) q
  obtain ⟨y, hy⟩ := into u hh
  let := b.hom.toAlgebra
  let f : P.Ring →ₐ[A] B := ⟨y.hom, fun x => congr($(hy).hom x)⟩
  have e : (p.map b.hom).divX = p.divX.map b.hom := by
    ext; rw [coeff_divX, coeff_map, coeff_map, coeff_divX]
  exact ⟨f P.X, by rw [e, eval_map, eval_map]; exact val f⟩

abbrev J (I : Ideal A) := I.map (φ I).hom

lemma solveH (p : (H I)[X]) (hm : p.Monic) (hz : p.coeff 0 ∈ J I)
    (hu : IsUnit ((quot (J I)).hom (p.coeff 1))) :
    ∃ x, p.eval x = 0 ∧ IsUnit (p.divX.eval x) := by
  obtain ⟨t, ht⟩ := from_stage_fin p.coeffs
  obtain ⟨q, rfl, -, hq⟩ :=
    lifts_and_natDegree_eq_and_monic ((lifts_iff_coeffs_subset_range p).mpr ht) hm
  refine solve _ (fun _ => into t) q hq ?_
  intro T r hr
  have h := (map_ker ..).mp hr
  obtain ⟨y, hy⟩ := (thin I _ h).exists
  have hj : J I ≤ RingHom.ker y.hom := (map_ker ..).mpr (by rwa [hy])
  obtain ⟨z, e⟩ := exists_quot hj
  have eq0 : leg t ≫ inc t = φ I := Under.w _
  have eq : inc t ≫ y = r :=
    ((hood t).thin _ h).unique (by rw [← Category.assoc, eq0, hy]) rfl
  rw [coeff_map] at hz hu
  rw [← eq]
  exact ⟨hj hz, by rw [← e]; exact hu.map z.hom⟩

lemma root_mem {p : (H I)[X]} {x} (hx : p.eval x = 0)
    (hu : IsUnit (p.divX.eval x)) {K : Ideal (H I)} (hz : p.coeff 0 ∈ K) :
    x ∈ K := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (hu.map (Ideal.Quotient.mk K)).mul_left_eq_zero.mp
  rw [← map_mul]
  have e := congrArg (eval x) (X_mul_divX_add p)
  rw [eval_add, eval_mul, eval_X, eval_C, hx] at e
  rw [eq_neg_of_add_eq_zero_left e, map_neg, Ideal.Quotient.eq_zero_iff_mem.mpr hz, neg_zero]

lemma unitH (c : H I) (hu : IsUnit ((quot (J I)).hom c)) : IsUnit c := by
  let p := X * (X + Polynomial.C c)
  have hz : p.coeff 0 = 0 := by simp [p]
  have h1 : p.coeff 1 = c := by simp [p, coeff_X_mul]
  obtain ⟨x, hx, hv⟩ := solveH p (monic_X.mul (monic_X_add_C _))
    (by rw [hz]; exact zero_mem _) (by rwa [h1])
  have ez : x = 0 := root_mem hx hv (K := ⊥) hz
  rwa [ez, ← coeff_zero_eq_eval_zero, coeff_divX, zero_add, h1] at hv

theorem henselian (I : Ideal A) : HenselianRing (H I) (J I) where
  jac := by
    intro x hx
    refine Ideal.mem_jacobson_iff.mpr (fun y => ?_)
    have u : IsUnit (y*x + 1) := by
      apply unitH
      have h : (quot (J I)).hom x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      rw [map_add, map_mul, h, map_one, mul_zero, zero_add]
      exact isUnit_one
    obtain ⟨z, hz⟩ := u.exists_left_inv
    rw [mul_add, mul_one, ← mul_assoc] at hz
    exact ⟨z, sub_eq_zero.mpr hz⟩
  is_henselian p hp a hz hu := by
    rw [← taylor_coeff_zero] at hz
    obtain ⟨x, hx, hv⟩ := solveH (taylor a p) (hp.comp_X_add_C a) hz
      (by rw [taylor_coeff_one]; exact hu)
    exact ⟨x+a, (taylor_eval ..).symm.trans hx,
      by rw [add_sub_cancel_right]; exact root_mem hx hv hz⟩

end Root

variable {R S : CommRingCat.{u}}

public lemma smooth_lift (i : R ⟶ A) (s : R ⟶ S) (hs : s.hom.Smooth)
    [HenselianRing A I] (x : S ⟶ CommRingCat.of (A ⧸ I))
    (hx : s ≫ x = i ≫ quot I) : ∃ y, s ≫ y = i ∧ y ≫ quot I = x := by
  let := s.hom.toAlgebra
  let := i.hom.toAlgebra
  have : Algebra.Smooth R S := hs
  let f : S →ₐ[R] (A ⧸ I) := ⟨x.hom, fun a => congr($(hx).hom a)⟩
  obtain ⟨g, hg⟩ := RingTheory.HenselianPair.smooth_lift I f
  refine ⟨CommRingCat.ofHom g.toRingHom, ?_, ?_⟩
  · ext a; exact g.commutes a
  · ext a; exact hg a

lemma smooth_lift_thin {b : A ⟶ B} (h : IsThin I b)
    [HenselianRing B (I.map b.hom)]
    (i : R ⟶ A) (s : R ⟶ S) (hs : s.hom.Smooth)
    (x : S ⟶ CommRingCat.of (A ⧸ I)) (hx : s ≫ x = i ≫ quot I) :
    ∃ y, s ≫ y = i ≫ b ∧ y ≫ h.sectionMap = x := by
  obtain ⟨u, hu⟩ := exists_quot ((map_ker b (quot (I.map b.hom))).mp (ker_quot _).ge)
  obtain ⟨y, hy, e⟩ := smooth_lift (I := I.map b.hom) (i ≫ b) s hs (x ≫ u)
    (by rw [← Category.assoc, hx, Category.assoc, hu, Category.assoc])
  obtain ⟨v, hv⟩ := exists_quot h.ker.ge
  have : Epi (quot I) := ConcreteCategory.epi_of_surjective _ Ideal.Quotient.mk_surjective
  have uv : u ≫ v = 𝟙 _ := by
    rw [← cancel_epi (quot I), ← Category.assoc, hu, Category.assoc, hv,
      h.sectionMap_eq, Category.comp_id]
  exact ⟨y, hy, by rw [← hv, ← Category.assoc, e, Category.assoc, uv, Category.comp_id]⟩

lemma descend {K : Type u} [SmallCategory K] [IsFiltered K]
    (F : K ⥤ Under A) (c : Cocone F) (hc : IsColimit c)
    (i : R ⟶ A) (s : R ⟶ S) (hs : s.hom.FinitePresentation)
    (y : S ⟶ c.pt.right) (hy : s ≫ y = i ≫ c.pt.hom) :
    ∃ (k : K) (z : S ⟶ (F.obj k).right),
      s ≫ z = i ≫ (F.obj k).hom ∧ y = z ≫ (c.ι.app k).right := by
  let α : (Functor.const K).obj R ⟶ F ⋙ Under.forget A := {
    app := fun k => i ≫ (F.obj k).hom
    naturality := fun k l f => by
      change 𝟙 R ≫ i ≫ (F.obj l).hom = (i ≫ _) ≫ (F.map f).right
      rw [Category.id_comp, Category.assoc, Under.w] }
  exact RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
    R _ α s _ (isColimitOfPreserves (Under.forget A) hc) hs y (fun k => by
      change s ≫ y = (i ≫ _) ≫ (c.ι.app k).right
      rw [hy, Category.assoc, Under.w]
      rfl)

/--
Suppose `Spec B` and `V(I)` are closed in `Spec A`, and we have a point `x` of a smooth
affine on their intersection `V(M)` in `Spec B`. There is an affine étale neighbourhood
of `V(I)` in `Spec A` (iso over `V(I)`) whose restriction to `Spec B` carries a point
extending `x`.
-/
public theorem extend (p : A ⟶ B) (hp : Function.Surjective p.hom)
    (I : Ideal A) (M : Ideal B) (he : I.map p.hom = M)
    (i : R ⟶ B) (s : R ⟶ S) (hs : s.hom.Smooth)
    (x : S ⟶ CommRingCat.of (B ⧸ M)) (hx : s ≫ x = i ≫ quot M) :
    ∃ (T : CommRingCat) (u : A ⟶ T) (z : S ⟶ pushout u p)
      (w : pushout u p ⟶ CommRingCat.of (B ⧸ M)),
      IsHood I u ∧ s ≫ z = i ≫ pushout.inr u p ∧
        pushout.inr u p ≫ w = quot M ∧ z ≫ w = x := by
  subst M
  have thin' := (thin I).baseChange (IsPushout.of_hasPushout (φ I) p)
  let : HenselianRing _ ((I.map p.hom).map (pushout.inr (φ I) p).hom) := by
    have := henselian I
    rw [Ideal.map_map, ← CommRingCat.hom_comp, ← pushout.condition,
      CommRingCat.hom_comp, ← Ideal.map_map]
    exact RingTheory.HenselianPair.integral (J I) _ (RingHom.isIntegral_of_surjective _
      (RingHom.surjective_isStableUnderBaseChange.pushout_inl RingHom.surjective_respectsIso _ _ hp))
  obtain ⟨y, hy, e⟩ := smooth_lift_thin thin' i s hs x hx
  obtain ⟨t, z, hz, ez⟩ := descend _ _
    (isColimitOfPreserves (Under.pushout p) (colimit.isColimit (sys I)))
    i s hs.finitePresentation y hy
  let m : pushout (leg t) p ⟶ pushout (φ I) p :=
    ((Under.pushout p).map (colimit.ι _ t)).right
  change y = z ≫ m at ez
  have hm : pushout.inr (leg t) p ≫ m = pushout.inr (φ I) p :=
    Under.w ((Under.pushout p).map (colimit.ι _ t))
  exact ⟨_, _, z, m ≫ thin'.sectionMap, hood t, hz,
    (Category.assoc ..).symm.trans (by rw [hm, thin'.sectionMap_eq]),
    (Category.assoc ..).symm.trans (ez ▸ e)⟩

/-- The neighbourhood condition extends to Henselian thickenings. -/
public lemma IsHood.hens {f : A ⟶ B} (h : IsHood I f)
    (x : A ⟶ C) (K : Ideal C) [HenselianRing C K] (hx : I.map x.hom ≤ K) :
    ∃! y : B ⟶ C, f ≫ y = x := by
  have h0 := h.thin _ ((map_ker x (quot K)).mp (by rwa [ker_quot]))
  obtain ⟨z, hz⟩ := h0.exists
  have sm := ((f.hom.etale_iff_formallyUnramified_and_smooth).mp h.etale).2
  obtain ⟨y, hy, e⟩ := smooth_lift x f sm z hz
  refine ⟨y, hy, fun v (hv : f ≫ v = x) => ?_⟩
  have q : v ≫ quot K = y ≫ quot K := h0.unique (by rw [← Category.assoc, hv]) (by rwa [e])
  let := f.hom.toAlgebra
  let := x.hom.toAlgebra
  have : Algebra.Etale A B := h.etale
  have t := RingTheory.HenselianPair.unramified_ext (S := B) (R := A) K HenselianRing.jac
    ⟨v.hom, fun a => congr($(hv).hom a)⟩ ⟨y.hom, fun a => congr($(hy).hom a)⟩
    (fun a => congr($(q).hom a))
  exact congrArg (fun r => CommRingCat.ofHom r.toRingHom) t

public lemma IsHood.thicken {f : A ⟶ B} (h : IsHood I f) (K : Ideal A)
    (hx : I ≤ K.radical) : IsHood K f := by
  refine ⟨?_, h.etale⟩
  intro C x hk
  have := RingTheory.HenselianPair.of_le_radical (⊥ : Ideal C) _ le_rfl
  refine h.hens x (⊥ : Ideal C).radical (Ideal.map_le_iff_le_comap.mpr ?_)
  intro a ha
  obtain ⟨n, hn⟩ := hx ha
  exact ⟨n, by rw [← map_pow]; exact hk hn⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Pullback.Hood
