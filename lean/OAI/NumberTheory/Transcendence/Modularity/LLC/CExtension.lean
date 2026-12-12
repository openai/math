module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.TFiber
public import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Algebra.Algebra.Rat
import OAI.NumberTheory.Transcendence.Deep.Absolute.Center
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# An arithmetic extension principle

To construct a morphism from a normal scheme in mixed characteristic,
we work with its generic geometric points over a large algebraically
closed field. An equivariant prescription of outputs is enough, provided
that, when specializing via valuation rings to a given point, all output
limits exist and are constrained to one affine open.

This file is general within this setup; we exploit it in the construction
of maps on integral models of modular curves.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Extension

variable {K : Type} [Field K]

/-- Our conditions on the source: normal local rings, and enough
geometric generic points. We separately assume locally finite type. -/
structure Good (X : Scheme.{0}) (K : Type) [Field K] : Prop where
  dom (x : X) : IsDomain (X.Os x)
  normal (x : X) : IsIntegrallyClosed (X.Os x)
  exists_generic (x : X) :
    ∃ p : X.pt K, IsMax p.support ∧ p.support ⤳ x

variable {X Y : Scheme.{0}}

lemma Good.reduced (h : Good X K) : AlgebraicGeometry.IsReduced X := by
  have hd := h.dom
  exact @isReduced_of_isReduced_stalk _
    (fun x => (inferInstance : _root_.IsReduced (X.Os x)))

abbrev Generic (X : Scheme.{0}) (K : Type) [Field K] :=
  {p : X.pt K // IsMax p.support}

lemma Good.dense (h : Good X K) :
    DenseRange (fun p : Generic X K => p.val.support) := by
  intro x
  obtain ⟨p,hp,hs⟩ := h.exists_generic x
  refine closure_mono (Set.singleton_subset_iff.mpr ?_) hs.mem_closure
  exact ⟨⟨p,hp⟩,rfl⟩

lemma Good.ext (h : Good X K) [IsSeparated (toZ Y)] {f g : X ⟶ Y}
    (eq : ∀ p : X.pt K, IsMax p.support → f.pt p = g.pt p) :
    f = g :=
  have := h.reduced
  Scheme.Hom.ext_geom_dense (toZ Y) (Subsingleton.elim ..) _ h.dense
    (fun p => eq p.val p.property)

lemma max_iff_open (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    IsMax (f x) ↔ IsMax x := by
  simp only [← Order.coheight_eq_zero, coheight_eq_of_isOpenImmersion]

lemma Good.open (h : Good Y K) (f : X ⟶ Y) [IsOpenImmersion f] :
    Good X K := by
  have hd := h.dom
  have hn := h.normal
  let e (x : X) : Y.Os (f x) ≃+* X.Os x := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  refine ⟨fun x => MulEquiv.isDomain _ (e x).symm.toMulEquiv,
    fun x => IsIntegrallyClosed.of_equiv (e x), fun x => ?_⟩
  obtain ⟨p,hp,hs⟩ := h.exists_generic (f x)
  obtain ⟨p,rfl⟩ := (Scheme.pt.mem_range_pt_iff f p).mpr
    (hs.mem_open f.isOpenEmbedding.isOpen_range (Set.mem_range_self _))
  exact ⟨p,(max_iff_open f _).mp hp,f.isEmbedding.isInducing.specializes_iff.mp hs⟩

private lemma max_iff (f : X ⟶ Y) (hi : Function.Injective f) [Flat f] (x : X) :
    IsMax (f x) ↔ IsMax x := by
  have hm : Monotone f := fun _ _ h => Specializes.map h f.continuous
  constructor
  · intro h y hy
    exact (hi (Specializes.antisymm (hm hy) (h (hm hy))).eq).le
  · intro h y hy
    obtain ⟨a,ha,rfl⟩ := Flat.generalizingMap f hy
    exact hm (h ha)

lemma injective_iff_max {x : X} [IsDomain (X.Os x)] (i : X.Os x →+* K) :
    Function.Injective i ↔ IsMax ((X.ptOs x).map i).support := by
  let r : Sp (X.Os x) ⟶ X := (X.ptOs x).hom
  have hi : Function.Injective r := (X.fromSpecStalk x).injective
  have : Flat r := by dsimp [r]; infer_instance
  change _ ↔ IsMax (r (Sp.pt i).support)
  rw [max_iff _ hi,
    ← Order.coheight_eq_zero, ← idealHeight_eq_coheight,
    Ideal.height_eq_zero_iff_eq_bot, Sp.support_asIdeal_field,
    ← RingHom.injective_iff_ker_eq_bot]
  simp

private lemma sp_map {x y : X} (e : y ⤳ x) :
    ∃ i, (X.ptOs x).map i = X.ptOs y :=
  ⟨_, Scheme.pt.ext (Scheme.SpecMap_stalkSpecializes_fromSpecStalk e)⟩

lemma Good.embedding (h : Good X K) (x : X) :
    ∃ i : X.Os x →+* K, Function.Injective i := by
  have := h.dom x
  obtain ⟨p,hp,e⟩ := h.exists_generic x
  obtain ⟨g,hg⟩ := sp_map e
  exact ⟨p.evalOs.comp g, by rwa [injective_iff_max, ← Scheme.pt.map_map,
    hg,p.ptOs_map_evalOs]⟩

/-! ## Gluing -/

lemma map_injective [IsSeparated (toZ Y)]
    {A B : Type} [CommRing A] [CommRing B]
    (i : A →+* B) (hi : Function.Injective i) :
    Function.Injective (fun y : Y.pt A => y.map i) :=
  fun x y => RegularCenter.eq_pt_of_separated (toZ Y) i hi x y
    (Scheme.pt.ext (Subsingleton.elim ..))

variable [LocallyOfFiniteType (toZ X)]

lemma Good.glue (h : Good X K) [IsSeparated (toZ Y)] [LocallyOfFiniteType (toZ Y)]
    (F : Generic X K → Y.pt K)
    (H : ∀ x : X, ∃ y : Y.pt (X.Os x), ∀ (i : X.Os x →+* K)
      (hp : IsMax ((X.ptOs x).map i).support),
      y.map i = F ⟨_,hp⟩) :
    ∃ f : X ⟶ Y, ∀ p : Generic X K, f.pt p.val = F p := by
  have := LocallyOfFiniteType.isLocallyNoetherian (toZ X)
  choose y ey using H
  have restrict (x z : X) (g) (hg : (X.ptOs x).map g = X.ptOs z) :
      (y x).map g = y z := by
    have := h.dom z
    obtain ⟨j,hj⟩ := h.embedding z
    have he : (X.ptOs x).map (j.comp g) = (X.ptOs z).map j := by rw [← Scheme.pt.map_map,hg]
    have hp := (injective_iff_max _).mp hj
    apply map_injective j hj
    dsimp only
    rw [Scheme.pt.map_map,ey _ _ (by rwa [he]),ey _ _ hp]
    exact congrArg _ (Subtype.ext he)
  obtain ⟨f,hf⟩ := Scheme.exists_hom_of_localPt (Y := Y)
    (fun p => (y p.support).map p.evalOs)
    (by
      intro A B _ _ _ _ p r
      obtain ⟨g,hg⟩ := sp_map (p.specializes_support_map r)
      have he : (p.map r).evalOs.comp g = r.comp p.evalOs := by
        apply Scheme.ptOs_map_injective
        rw [← Scheme.pt.map_map,hg,← Scheme.pt.map_map,
          Scheme.pt.ptOs_map_evalOs,p.ptOs_map_evalOs]
      rw [← restrict _ _ _ hg, Scheme.pt.map_map, he, Scheme.pt.map_map])
    (toZ X) (toZ Y) (fun _ => Scheme.pt.ext (Subsingleton.elim ..))
  refine ⟨f, ?_⟩
  rintro ⟨p,hp⟩
  rw [hf, ey _ _ (by simpa using hp)]
  exact congrArg _ (Subtype.ext p.ptOs_map_evalOs)

/-! ## Local algebra -/

section

variable {A : Type} [CommRing A]
variable [IsAlgClosed K] [CharZero K]

private lemma conjugate_field {L : Type} [Field L] [Algebra.EssFiniteType ℤ L]
    (i j : L →+* K) :
    ∃ σ : K ≃+* K, ∀ x, σ (i x) = j x := by
  have := i.charZero
  have := Algebra.EssFiniteType.of_comp ℤ ℚ L
  let f : L →ₐ[ℚ] K := {i with commutes' := fun q => by simp}
  let g : L →ₐ[ℚ] K := {j with commutes' := fun q => by simp}
  suffices ∃ σ : K ≃ₐ[ℚ] K, ∀ x : f.fieldRange, σ x = g (f.equivFieldRange.symm x) by
    obtain ⟨σ,hσ⟩ := this
    exact ⟨σ.toRingEquiv, fun x => (hσ (f.equivFieldRange x)).trans
      (congrArg g (f.equivFieldRange.symm_apply_apply x))⟩
  change ∃ σ : K ≃ₐ[ℚ] K, ∀ x : f.fieldRange, σ x =
    (g.comp f.equivFieldRange.symm.toAlgHom) x
  suffices ∀ S : IntermediateField ℚ K, S.FG → ∀ h : S →ₐ[ℚ] K,
      ∃ σ : K ≃ₐ[ℚ] K, ∀ x : S, σ x = h x from
    this f.fieldRange (IntermediateField.essFiniteType_iff.mp
      (Algebra.EssFiniteType.of_surjective _ f.equivFieldRange.surjective)) _
  rintro S ⟨s,rfl⟩
  exact Fields.exists_extend_adjoin s.finite_toSet

open scoped nonZeroDivisors in
private lemma conjugate (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra.EssFiniteType ℤ A]
    {i j : A →+* K} (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ σ : K ≃+* K, (σ : K →+* K).comp i = j := by
  have := Algebra.EssFiniteType.of_isLocalization F A⁰
  have hc : Algebra.EssFiniteType ℤ F := Algebra.EssFiniteType.comp ℤ A F
  obtain ⟨σ,hσ⟩ := conjugate_field
    (IsFractionRing.lift (K := F) hi) (IsFractionRing.lift hj)
  refine ⟨σ, RingHom.ext fun x => ?_⟩
  simpa only [IsFractionRing.lift_algebraMap] using! hσ (algebraMap A _ x)

variable [IsLocalRing A] [IsIntegrallyClosed A]

private lemma mem_frac {F : Type} [Field F] [Algebra A F] [IsFractionRing A F]
    {x : F}
    (H : ∀ (V : ValuationSubring F) (i : A →+* V) [IsLocalHom i],
      (algebraMap V F).comp i = algebraMap A F → x ∈ V) :
    ∃ a, algebraMap A F a = x := by
  let R := LocalSubring.range (algebraMap A F)
  let g : A →+* R.toSubring := (algebraMap A F).rangeRestrict
  have hg : Function.Surjective g := (algebraMap A F).rangeRestrict_surjective
  have : IsIntegrallyClosedIn R.toSubring F := by
    let := g.toAlgebra
    have : IsScalarTower A R.toSubring F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsIntegral A R.toSubring := ⟨(RingHom.isIntegral_of_surjective g hg)⟩
    exact Subring.isIntegrallyClosedIn_iff.mpr fun _ hy =>
      (isIntegrallyClosed_iff F).mp inferInstance (isIntegral_trans _ hy)
  by_contra hn
  obtain ⟨V,⟨h,h'⟩,hx⟩ := R.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := x) hn
  have : IsLocalHom g := IsLocalHom.of_surjective g hg
  exact hx (@H V ((Subring.inclusion h).comp g)
    (RingHom.isLocalHom_comp (Subring.inclusion h) g) rfl)

variable {i : A →+* K}

private lemma mem_aux (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    (hi : Function.Injective i) {x : K}
    (gal : ∀ σ : K ≃+* K, (σ : K →+* K).comp i = i → σ x = x)
    (val : ∀ (V : ValuationSubring K) (j : A →+* V) [IsLocalHom j],
      (algebraMap V K).comp j = i → x ∈ V) :
    ∃ a, i a = x := by
  let l : F →+* K := IsFractionRing.lift hi
  have hl (a) : l (algebraMap A F a) = i a := IsFractionRing.lift_algebraMap _ _
  have := l.charZero
  let := l.toAlgebra
  obtain ⟨y,hy⟩ := (Fields.fixed_iff F x).mp fun σ =>
    gal σ.toRingEquiv (RingHom.ext fun a => by rw [RingHom.comp_apply, ← hl]; exact σ.commutes _)
  change l y = x at hy
  subst x
  suffices ∃ a, algebraMap A F a = y by
    obtain ⟨a,rfl⟩ := this
    exact ⟨a,(hl a).symm⟩
  apply mem_frac
  intro V j _ hj
  obtain ⟨W,hW,hu⟩ := IsLocalRing.exists_factor_valuationRing (l.comp (algebraMap V F))
  let g : V →+* W := (l.comp (algebraMap V F)).codRestrict W.toSubring hW
  have : IsLocalHom g := hu
  have hw := val W (g.comp j) (RingHom.ext fun a =>
    (congrArg l (RingHom.congr_fun hj a)).trans (hl a))
  by_contra hn
  have hb := V.inv_mem_nonunits_iff.mpr (Or.inr hn)
  change y⁻¹ ∈ (V.nonunits : Set F) at hb
  rw [← ValuationSubring.image_maximalIdeal] at hb
  obtain ⟨b,hb,hby⟩ := hb
  refine hb (IsUnit.of_map g _ (isUnit_iff_exists_inv.mpr ⟨⟨l y,hw⟩, Subtype.ext ?_⟩))
  have hy : y ≠ 0 := fun h => hn (h.symm ▸ V.zero_mem)
  change l b * l y = 1
  rw [← map_mul,hby,inv_mul_cancel₀ hy,map_one]

variable [IsDomain A]

lemma mem_of_fixed_integral (hi : Function.Injective i) {x : K}
    (gal : ∀ σ : K ≃+* K, (σ : K →+* K).comp i = i → σ x = x)
    (val : ∀ (V : ValuationSubring K) (j : A →+* V) [IsLocalHom j],
      (algebraMap V K).comp j = i → x ∈ V) :
    ∃ a, i a = x :=
  mem_aux (FractionRing A) hi gal val

private lemma integral_affine {R : Type} [CommRing R]
    (y : (Sp R).pt K) (hi : Function.Injective i)
    (gal : ∀ σ : K ≃+* K, (σ : K →+* K).comp i = i → y.map σ = y)
    (val : ∀ (V : ValuationSubring K) (j : A →+* V) [IsLocalHom j],
      (algebraMap V K).comp j = i → ∃ z, Scheme.pt.map z (algebraMap V K) = y) :
    ∃ z, Scheme.pt.map z i = y := by
  have coord (r : R) : ∃ a, i a = y.toRingHom r := by
    apply mem_of_fixed_integral hi
    · intro σ e
      convert congrArg (fun y : (Sp R).pt K => y.toRingHom r) (gal σ e)
      rw [Sp.toRingHom_map]; rfl
    intro V j _ e
    obtain ⟨z,hz⟩ := val V j e
    rw [← hz, Sp.toRingHom_map]
    exact (z.toRingHom r).property
  choose l hl using coord
  let g : R →+* A :=
    { toFun := l
      map_zero' := hi (by simp [hl])
      map_one' := hi (by simp [hl])
      map_mul' := fun a b => hi (by simp [hl])
      map_add' := fun a b => hi (by simp [hl]) }
  refine ⟨Sp.pt g, Sp.ptEquiv.injective ?_⟩
  change ((Sp.pt g).map i).toRingHom = _
  rw [Sp.toRingHom_map, Sp.toRingHom_pt]
  exact RingHom.ext hl

lemma integral_pt (y : Y.pt K) (hi : Function.Injective i)
    (gal : ∀ σ : K ≃+* K, (σ : K →+* K).comp i = i → y.map σ = y)
    (U : Y.Opens) (hu : IsAffineOpen U)
    (val : ∀ (V : ValuationSubring K) (j : A →+* V) [IsLocalHom j],
      (algebraMap V K).comp j = i →
        ∃ z : Y.pt V, z.map (algebraMap V K) = y ∧ z.support ∈ U) :
    ∃ z : Y.pt A, z.map i = y := by
  have hy : y.support ∈ U := by
    obtain ⟨V,hV,hl⟩ := IsLocalRing.exists_factor_valuationRing i
    obtain ⟨z,rfl,hz⟩ := @val V _ hl rfl
    exact (z.specializes_support_map _).mem_open U.isOpen hz
  obtain ⟨p,rfl⟩ := (Scheme.pt.mem_range_pt_iff hu.fromSpec y).mpr
    (by rw [hu.range_fromSpec]; exact hy)
  obtain ⟨z,hz⟩ := integral_affine (R := Γ(Y,U)) p hi
    (fun σ e => hu.fromSpec.pt_injective ((Scheme.pt.pt_map ..).trans (gal σ e)))
    (by
      intro V j _ e
      obtain ⟨z,hz,hu'⟩ := val V j e
      obtain ⟨b,rfl⟩ := (Scheme.pt.mem_range_pt_iff hu.fromSpec z).mpr
        (by rw [hu.range_fromSpec]; exact hu')
      exact ⟨b,hu.fromSpec.pt_injective ((Scheme.pt.pt_map ..).trans hz)⟩)
  exact ⟨hu.fromSpec.pt z,(Scheme.pt.pt_map ..).symm.trans (congrArg hu.fromSpec.pt hz)⟩

end

variable [IsAlgClosed K] [CharZero K]

private lemma ess (x : X) : Algebra.EssFiniteType ℤ (X.Os x) := by
  rw [← RingHom.essFiniteType_algebraMap]
  exact (congrArg RingHom.EssFiniteType (Subsingleton.elim _ _)).mp
    ((toZ X).fpAt x).essFiniteType_affine

/-- Arithmetic extension principle.

To give a map out of X, prescribe its output on each generic K-point,
compatibly with automorphisms of K. Then check the following: for
each source scheme point x, choose an affine open U of the target.
For any valuation ring of K with a specialization from a generic
point to x, the output extends over the valuation ring, into U.
-/
theorem Good.extend (h : Good X K) [LocallyOfFiniteType (toZ Y)]
    [IsSeparated (toZ Y)] (F : Generic X K → Y.pt K)
    (gal : ∀ (σ : K ≃+* K) (p q : Generic X K), p.val.map σ = q.val →
      (F p).map σ = F q)
    (val : ∀ x : X, ∃ U : Y.Opens, IsAffineOpen U ∧
      ∀ (V : ValuationSubring K) (p : Generic X K) (z : X.pt V),
        z.map (algebraMap V K) = p.val → z.support = x →
        ∃ y : Y.pt V, y.map (algebraMap V K) = F p ∧ y.support ∈ U) :
    ∃ f : X ⟶ Y, ∀ p : Generic X K, f.pt p.val = F p := by
  apply h.glue
  intro x
  have := h.dom x
  have := h.normal x
  have := ess x
  obtain ⟨U,hu,hv⟩ := val x
  obtain ⟨i,hi⟩ := h.embedding x
  let p : Generic X K := ⟨_,(injective_iff_max i).mp hi⟩
  obtain ⟨y,hy⟩ := integral_pt (F p) hi
    (fun σ e => gal σ p p (by simp [p,e]))
    U hu (fun V j _ e => hv V p ((X.ptOs x).map j)
      (by simp [p,e]) (by rw [Scheme.pt.support_map,Scheme.pt.support_ptOs]))
  refine ⟨y,fun j hp => ?_⟩
  obtain ⟨σ,rfl⟩ := conjugate (FractionRing (X.Os x)) hi
    ((injective_iff_max j).mpr hp)
  rw [← Scheme.pt.map_map, hy]
  exact gal σ p _ (Scheme.pt.map_map ..)

omit [LocallyOfFiniteType (toZ X)] [IsAlgClosed K] [CharZero K] in
/-- Every scheme point admits a specialization test from a geometric generic point. -/
lemma Good.exists_test (h : Good X K) (x : X) :
    ∃ (V : ValuationSubring K) (z : X.pt V),
      IsMax (z.map (algebraMap V K)).support ∧ z.support = x := by
  have := h.dom x
  obtain ⟨i,hi⟩ := h.embedding x
  obtain ⟨V,hV,hl⟩ := IsLocalRing.exists_factor_valuationRing i
  let j : X.Os x →+* V := i.codRestrict V.toSubring hV
  have : IsLocalHom j := hl
  refine ⟨V,(X.ptOs x).map j,?_, by rw [Scheme.pt.support_map, Scheme.pt.support_ptOs]⟩
  rw [Scheme.pt.map_map]
  exact (injective_iff_max i).mp hi

/-! ## Fiber transitivity via invariant functions -/

variable {W : Scheme.{0}} (f : W ⟶ X)

/-- Proper-cover descent of maps to affine space (and affine varieties).
Here we only need constancy on generic fibers. -/
theorem Good.descend (h : Good X K) (hw : Good W K)
    [IsProper f] [Surjective f]
    (mx : ∀ z : W, IsMax z → IsMax (f z))
    [IsAffine Y] [LocallyOfFiniteType (toZ Y)]
    (g : W ⟶ Y) (inv : ∀ a b : W.pt K, f.pt a = f.pt b →
      IsMax (f.pt a).support → g.pt a = g.pt b) :
    ∃ g' : X ⟶ Y, g = f ≫ g' := by
  choose lift hl using fun p : Generic X K => f.ac_surjective p.val
  obtain ⟨g',hg⟩ := h.extend (Y := Y) (fun p => g.pt (lift p))
    (by
      intro σ p q e
      rw [← Scheme.pt.pt_map]
      apply inv <;> rw [Scheme.pt.pt_map, hl, e]
      · rw [hl]
      · exact q.property)
    (by
      intro _
      refine ⟨⊤,isAffineOpen_top _, fun V p z e _ => ?_⟩
      obtain ⟨w,hw,-⟩ := RegularCenter.lift_pt_of_proper f z (lift p) ((hl p).trans e.symm)
      exact ⟨g.pt w, by rw [← Scheme.pt.pt_map, hw], trivial⟩)
  refine ⟨g',hw.ext (fun a ha => ?_)⟩
  let p : Generic X K := ⟨f.pt a,mx a.support ha⟩
  exact (inv a _ (hl p).symm p.property).trans (hg p).symm

variable {k : Type} [Field k]

section

variable [IsProper f] [Surjective f] (h : Good X K) (hw : Good W K)
variable (mx : ∀ z : W, IsMax z → IsMax (f z))
include h hw mx

private lemma scalar
    (c : ∀ {R : Type} [CommRing R], W.pt R → R)
    (nat : ∀ {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) (w : W.pt R),
      c (w.map i) = i (c w))
    (inv : ∀ a b : W.pt K, f.pt a = f.pt b → IsMax (f.pt a).support → c a = c b)
    (x y : W.pt k) (eq : f.pt x = f.pt y) :
    c x = c y := by
  let L := Sp (Polynomial ℤ)
  have : LocallyOfFiniteType (toZ L) := by
    rw [Subsingleton.elim (toZ L) (Sp.map (algebraMap ℤ _))]
    exact HasRingHomProperty.Spec_iff.mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨g,hg⟩ := Scheme.exists_hom_of_pt (X := W) (Y := L)
    (fun w => Sp.pt (Polynomial.aeval (c w)).toRingHom)
    (by
      intro R S _ _ w i
      rw [nat]
      apply Sp.ptEquiv.injective
      change Scheme.pt.toRingHom _ = Scheme.pt.toRingHom _
      rw [Sp.toRingHom_pt,Sp.toRingHom_map,Sp.toRingHom_pt]
      ext <;> simp)
  obtain ⟨g',rfl⟩ := h.descend f hw mx g (fun a b e he => by rw [hg,hg,inv a b e he])
  have e : (f ≫ g').pt x = (f ≫ g').pt y := congrArg g'.pt eq
  rw [hg,hg] at e
  simpa using congrArg (fun z : L.pt k => z.toRingHom Polynomial.X) e

variable {G : Type} [Group G] [Finite G]

/-- Propagate fiber transitivity in the affine case.
We form the orbit polynomial on a polynomial-valued function;
this trick handles small finite residue fields as well. -/
private lemma affine [IsAffine W] (d : G → (W ⟶ W))
    (comp : ∀ g g', d g ≫ d g' = d (g*g')) (one : d 1 = 𝟙 _)
    (gen : ∀ a b : W.pt K, f.pt a = f.pt b → IsMax (f.pt a).support →
      ∃ g : G, (d g).pt a = b)
    (x y : W.pt k) (eq : f.pt x = f.pt y) :
    ∃ g : G, (d g).pt x = y := by
  classical
  let := Fintype.ofFinite G
  by_contra! hn
  let coord {R : Type} [CommRing R] (w : W.pt R) : Γ(W,⊤) →+* R :=
    (W.isoSpec.hom.pt w).toRingHom
  have hne (g) : ∃ r, coord ((d g).pt x) r ≠ coord y r := by
    by_contra! h'
    exact hn g (W.isoSpec.hom.pt_injective (Sp.ptEquiv.injective (RingHom.ext h')))
  choose r hr using hne
  obtain ⟨idx,hi⟩ := Countable.exists_injective_nat G
  let c {R : Type} [CommRing R] (w : W.pt R) :=
    ∑ g, Polynomial.monomial (idx g) (coord w (r g))
  let P {R : Type} [CommRing R] (w : W.pt R) :=
    ∏ g, (Polynomial.X - Polynomial.C (c ((d g).pt w)))
  have nat {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) (w : W.pt R) :
      P (w.map i) = (P w).map (Polynomial.mapRingHom i) := by
    simp [P,c,coord,Scheme.pt.pt_map,Polynomial.map_prod,Polynomial.map_sum,
      Polynomial.map_monomial]
  have inv (a b : W.pt K) (e : f.pt a = f.pt b)
      (he : IsMax (f.pt a).support) : P a = P b := by
    obtain ⟨g,rfl⟩ := gen a b e he
    symm
    unfold P
    refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun g' => ?_
    rw [← Scheme.pt.pt_comp,comp]
    rfl
  have exy : P x = P y := by
    ext n m
    exact scalar f h hw mx (fun z => ((P z).coeff n).coeff m)
      (fun _ _ => by rw [nat,Polynomial.coeff_map]; simp)
      (fun a b e he => by rw [inv a b e he]) x y eq
  have ev : (P x).eval (c y) = 0 := by
    rw [exy]
    unfold P
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨1, Finset.mem_univ _, by simp [one]⟩
  obtain ⟨g,hg⟩ : ∃ g, c y = c ((d g).pt x) := by
    simpa [P, Polynomial.eval_prod, Finset.prod_eq_zero_iff,sub_eq_zero] using ev
  apply hr g
  simpa [c, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hi.eq_iff] using
    congrArg (fun p : Polynomial k => p.coeff (idx g)) hg.symm

end

/-- Fiber transitivity from geometric generic fiber transitivity. -/
theorem transitive [IsFinite f] [Surjective f] {G : Type} [Group G] [Finite G]
    (h : Good X K) (hw : Good W K)
    (mx : ∀ z : W, IsMax z → IsMax (f z))
    (d : G → (W ⟶ W))
    (over : ∀ g, d g ≫ f = f)
    (comp : ∀ g g', d g ≫ d g' = d (g*g')) (one : d 1 = 𝟙 _)
    (gen : ∀ a b : W.pt K, f.pt a = f.pt b → IsMax (f.pt a).support →
      ∃ g : G, (d g).pt a = b)
    (x y : W.pt k) (eq : f.pt x = f.pt y) :
    ∃ g : G, (d g).pt x = y := by
  obtain ⟨U,hU,hx⟩ := exists_isAffineOpen_mem_and_subset
    (x := (f.pt x).support) (show (f.pt x).support ∈ (⊤ : X.Opens) from trivial)
  let i := pullback.fst f U.ι
  let p := pullback.snd f U.ι
  have pb : IsPullback i p f U.ι := .of_hasPullback ..
  have : IsAffine U.toScheme := hU
  have := isAffine_of_isAffineHom p
  have : LocallyOfFiniteType (toZ U.toScheme) := by rw [← comp_toZ U.ι]; infer_instance
  obtain ⟨b,hb⟩ := (Scheme.pt.mem_range_pt_iff U.ι _).mpr
    (by rw [U.range_ι]; exact hx.1)
  let e (g) := pb.lift (i ≫ d g) p (by rw [Category.assoc,over,pb.w])
  have ei (g) : e g ≫ i = i ≫ d g := pb.lift_fst ..
  obtain ⟨g,hg⟩ := affine p (h.open U.ι) (hw.open i) (by
      intro z hz
      rw [← max_iff_open U.ι, ← Scheme.Hom.comp_apply, ← pb.w, Scheme.Hom.comp_apply]
      exact mx _ ((max_iff_open i _).mpr hz))
    e (fun g g' => by
      rw [← cancel_mono i, Category.assoc, ei g', ei, ← Category.assoc,ei g,Category.assoc,
        comp])
    (by rw [← cancel_mono i, ei, one, Category.comp_id, Category.id_comp])
    (by
      intro a b eq hm
      obtain ⟨g,hg⟩ := gen (i.pt a) (i.pt b) (by rw [pb.pt_comm,pb.pt_comm,eq])
        (by rw [pb.pt_comm]; exact (max_iff_open U.ι _).mpr hm)
      exact ⟨g, i.pt_injective (by rw [← Scheme.pt.pt_comp,ei,Scheme.pt.pt_comp,hg])⟩)
    (pb.ptLift x b hb.symm) (pb.ptLift y b (hb.trans eq).symm) (by simp)
  have h' := congrArg i.pt hg
  rw [← Scheme.pt.pt_comp,ei,Scheme.pt.pt_comp,pb.ptLift_fst,pb.ptLift_fst] at h'
  exact ⟨g,h'⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC.Extension
