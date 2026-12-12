module

public import OAI.NumberTheory.Transcendence.PeriodSystems.AnalyticBase
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineMarkings
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.IteratedPeriods.DiskDetection
import OAI.NumberTheory.Transcendence.Shared.Smooth

/-!
# Coordinates and generic points of affine probes

A generating family of regular functions gives analytic coordinates on the
lifted affine points. Genericity can be detected in every affine chart by
testing injectivity of evaluation at the lifted point.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open Analytic AlgebraicGeometry Set IteratedPeriods

attribute [local instance] MarkedBase.plots AffineProbe.plots

variable {W : MarkedBase} {K : IntermediateField ℚ ℂ}

namespace AffineProbe

variable (P : AffineProbe W K) {B : Type}

/-- Pointwise detection for functions; as in Portrait.Detection. -/
theorem eq_zero_of_eval_eq_zero (a : P.A) (h : ∀ v, P.eval v a = 0) : a = 0 := by
  have := isReduced_of_smooth K P.A
  exact (IteratedPeriods.isNilpotent_of_forall_complexPoint_eq_zero (K := K) (a := a) (P.surjective_eval.forall.mpr h)).eq_zero

theorem eq_of_eval_eq {a b : P.A} (h : ∀ v, P.eval v a = P.eval v b) : a = b :=
  sub_eq_zero.mp (P.eq_zero_of_eval_eq_zero _ (fun v => by rw [map_sub, h, sub_self]))

abbrev Generates (a : B → P.A) : Prop :=
  Function.Surjective (MvPolynomial.aeval (R := K) a)

theorem exists_generates : ∃ (B : Type) (_ : Fintype B) (a : B → P.A), P.Generates a := by
  classical
  obtain ⟨s,h⟩ := Algebra.FiniteType.out (R := K) (A := P.A)
  refine ⟨s, inferInstance, Subtype.val, ?_⟩
  rwa [Generates, ← AlgHom.range_eq_top, MvPolynomial.aeval_range, Subtype.range_val]

/-- Analytic points in coordinates. -/
abbrev Locus (a : B → P.A) :=
  ↥(range fun pt : P.A →ₐ[K] ℂ => pt ∘ a)

abbrev coord (a : B → P.A) (v : P.LiftedPoint) : P.Locus a := affineCoordinates a (P.eval v)

open Filter

theorem holIsoAt_coord {a : B → P.A} (ha : P.Generates a) (v : P.LiftedPoint) :
    HolIsoAt (P.coord a) v := by
  let c (y : P.Points) : P.Locus a := affineCoordinates a (Sol.equivAlgHom y)
  change HolIsoAt (c ∘ P.point) v
  refine HolIsoAt.comp ?_ (P.holIsoAt_point v)
  let q (z : P.Locus a) := z.property.choose
  have right (z : P.Locus a) : affineCoordinates a (q z) = z :=
    Subtype.ext z.property.choose_spec
  have M : AffineMarking a q :=
    ⟨P.field_le_qbar, inferInstance, ha, by
      rw [show (fun z => affineCoordinates a (q z)) = id from funext right]
      exact (Homeomorph.refl _).isLocalHomeomorph⟩
  refine ⟨regAt_subtype.mpr (regAt_pi'.mpr (Eventually.of_forall fun _ _ => Sol.regAt_apply _ _)),
    fun z => Sol.equivAlgHom.symm (q z), ?_, Eventually.of_forall ?_, Eventually.of_forall right⟩
  · refine Sol.regAt_iff.mpr (Eventually.of_forall fun z r =>
      M.eval_induction_on r (P := (HolAt · z)) (fun _ _ => regAt_const) (fun b => ?_)
        (fun _ _ => RegAt.add) (fun _ _ => RegAt.mul))
    have eq : (fun z => q z (a b)) = fun z => z.val b :=
      funext fun z => congrArg (fun y : P.Locus a => y.val b) (right z)
    rw [eq]
    exact regAt_subtype_val.apply b
  · intro y
    apply Sol.equivAlgHom.injective
    change q (c y) = Sol.equivAlgHom y
    have e := congrArg Subtype.val (right (c y))
    apply AlgHom.ext
    intro r
    obtain ⟨p,rfl⟩ := ha r
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply (Sol.equivAlgHom y),
        MvPolynomial.comp_aeval, MvPolynomial.comp_aeval]
    exact congrArg (fun b => MvPolynomial.aeval b p) e

theorem coordinateMarking {a : B → P.A} (ha : P.Generates a) : AffineMarking a P.eval :=
  ⟨P.field_le_qbar, inferInstance, ha, HolIsoAt.isLocalHomeomorph (P.holIsoAt_coord ha)⟩

theorem surjective_coord (a : B → P.A) : Function.Surjective (P.coord a) := by
  intro z
  obtain ⟨y,e⟩ := z.property
  obtain ⟨v,rfl⟩ := P.surjective_eval y
  exact ⟨v, Subtype.ext e⟩

end AffineProbe

open CategoryTheory hiding IsConnected

/-! ## Incomparability for changing fields -/

/-- As in Deep.SS.NCBaseChange's `integral_strictMono`. -/
private theorem strictMono_of_integral_affine {A k : Type} [CommRing A] [CommRing k]
    (f : Sp A ⟶ Sp k) [IsIntegralHom f] : StrictMono f := by
  obtain ⟨i,rfl⟩ : ∃ i : k →+* A, Sp.map i = f := ⟨_, Sp.map_pre _⟩
  let := i.toAlgebra
  have : Algebra.IsIntegral k A :=
    ⟨IsIntegralHom.SpecMap_iff.mp (inferInstance : IsIntegralHom (Sp.map i))⟩
  intro x y h
  have h' : y.asIdeal < x.asIdeal := (specOrderIsoPrimeSpectrum _).lt_iff_lt.mpr h
  have := (show PrimeSpectrum A from y).isPrime
  exact (specOrderIsoPrimeSpectrum _).lt_iff_lt.mp (Ideal.IsIntegral.under_lt_under (R := k) h')

private theorem eq_of_specializes_of_integral {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIntegralHom f]
    (x y : X) (hxy : x ⤳ y) (h : f x = f y) : x = y := by
  let z := f y
  let g := f.fiberToSpecResidueField z
  have : IsIntegralHom g := (inferInstance :
      IsIntegralHom (Limits.pullback.snd f (Y.fromSpecResidueField z)))
  have := isAffine_of_isAffineHom g
  let e := (f.fiberHomeo z).symm.trans (Scheme.homeoOfIso (f.fiber z).isoSpec)
  let a : f ⁻¹' {z} := ⟨x, h⟩
  let b : f ⁻¹' {z} := ⟨y, rfl⟩
  have le : e b ≤ e a := Scheme.le_iff_specializes.mpr
    (Specializes.map ((subtype_specializes_iff a b).mpr hxy) e.continuous)
  suffices e b = e a from congrArg Subtype.val (e.injective this).symm
  by_contra ne
  have strict : e b < e a := lt_iff_le_not_ge.mpr ⟨le, fun field_le_qbar =>
    ne ((Scheme.le_iff_specializes.mp field_le_qbar).antisymm (Scheme.le_iff_specializes.mp le)).eq⟩
  have hi : IsIntegralHom ((f.fiber z).isoSpec.inv ≫ g) := inferInstance
  exact (@strictMono_of_integral_affine _ _ _ _ _ hi _ _ strict).ne (Subsingleton.elim _ _)

private theorem isGenericPoint_iff_of_integral {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsIntegralHom f] [Surjective f] [IrreducibleSpace X] (x : X) :
    IsGenericPoint x univ ↔ IsGenericPoint (f x) univ := by
  have push (x : X) (hx : IsGenericPoint x univ) : IsGenericPoint (f x) univ := by
    have h := hx.image f.continuous
    rwa [image_univ, f.surjective.range_eq, closure_univ] at h
  refine ⟨push _, fun h => ?_⟩
  have gen := genericPoint_spec X
  rwa [← eq_of_specializes_of_integral f _ x (gen.specializes trivial) ((push _ gen).eq h)]

namespace MarkedBase

variable (W)

theorem integral_cart (h : W.field ≤ K) (h' : K ≤ qbar) : IsIntegralHom (W.cart h).hom := by
  let := (fieldInclusion h).toAlgebra
  have : Algebra.IsAlgebraic ℚ K :=
    .of_injective (IntermediateField.inclusion h') (RingHom.injective _)
  have : Algebra.IsAlgebraic W.field K := .tower_top (K := ℚ) _
  have : IsIntegralHom (Sp.map (fieldInclusion h)) :=
    IsIntegralHom.SpecMap_iff.mpr (Algebra.IsIntegral.isIntegral (R := W.field))
  exact MorphismProperty.of_isPullback (W.cart h).pb.flip inferInstance

theorem isGenericPoint_support_iff_coveringPoint (h : W.field ≤ K) (h' : K ≤ qbar) (t : W.Cover) :
    IsGenericPoint (W.support h t) univ ↔ IsGenericPoint (W.coveringPoint t).val.support univ := by
  have _ : Surjective (Sp.map (fieldInclusion h)) :=
    ⟨fun _ => ⟨Classical.ofNonempty, Subsingleton.elim _ _⟩⟩
  have _ : Surjective (W.cart h).hom :=
    MorphismProperty.of_isPullback (W.cart h).pb.flip inferInstance
  have := W.integral_cart h h'
  have := W.integral_baseChange h
  rw [← W.cart_baseChangeCoveringPoint h, Scheme.pt.support_pt]
  exact isGenericPoint_iff_of_integral _ _

theorem generic_iff_coveringPoint (t : W.Cover) :
    W.Generic t ↔ IsGenericPoint (W.coveringPoint t).val.support univ :=
  W.isGenericPoint_support_iff_coveringPoint W.field_le_qbar le_rfl t

theorem generic_iff_support (h : W.field ≤ K) (h' : K ≤ qbar) (t : W.Cover) :
    W.Generic t ↔ IsGenericPoint (W.support h t) univ := by
  rw [W.isGenericPoint_support_iff_coveringPoint h h', W.generic_iff_coveringPoint]

end MarkedBase

namespace AffineProbe.IsChart

variable {P : AffineProbe W K} (hP : P.IsChart)
include hP

theorem support_specializes (v u : P.LiftedPoint) :
    W.support P.le (P.lift v) ⤳ W.support P.le (P.lift u) ↔
      ∀ a, P.eval v a = 0 → P.eval u a = 0 := by
  have := hP.immersion
  rw [MarkedBase.support, MarkedBase.support, P.baseChangeCoveringPoint_lift, P.baseChangeCoveringPoint_lift]
  change (P.chart.pt (P.point v).pt).support ⤳ (P.chart.pt (P.point u).pt).support ↔ _
  rw [Scheme.pt.support_pt, Scheme.pt.support_pt,
    P.chart.isOpenEmbedding.isInducing.specializes_iff]
  change (@Specializes (PrimeSpectrum P.A) _ _ _) ↔ _
  refine (PrimeSpectrum.le_iff_specializes _ _).symm.trans ?_
  change (P.point v).pt.support.asIdeal ≤ (P.point u).pt.support.asIdeal ↔ _
  rw [Sp.support_asIdeal_field, Sp.support_asIdeal_field, Sol.toRingHom_pt, Sol.toRingHom_pt]
  rfl

/-- Genericity reads off in affine charts over qbar. In fact the
same assertion holds for charts over any of the smaller fields K,
and vanishing need only be tested on elements of the K-algebra. -/
theorem generic_iff (v : P.LiftedPoint) :
    W.Generic (P.lift v) ↔ ∀ a, P.eval v a = 0 → ∀ u, P.eval u a = 0 := by
  rw [W.generic_iff_support P.le P.field_le_qbar]
  refine ⟨fun h a ha u => (hP.support_specializes v u).mp (h.specializes trivial) a ha,
    fun h => ?_⟩
  have := (P.eval v).toRingHom.domain_nontrivial
  have D := (W.denseRange_support P.le).comp (f := P.lift) hP.holLarge_range_lift.dense
    (Scheme.pt.continuous_support.comp
      (continuous_subtype_val.comp (W.isCoveringMap_baseChangeCoveringPoint _).continuous))
  apply eq_univ_of_forall
  intro y
  refine closure_minimal ?_ isClosed_closure (D y)
  rintro _ ⟨u,rfl⟩
  exact specializes_iff_mem_closure.mp
    ((hP.support_specializes v u).mpr (fun a ha => h a ha u))

theorem generic_iff_injective (v : P.LiftedPoint) :
    W.Generic (P.lift v) ↔ Function.Injective (P.eval v) := by
  rw [hP.generic_iff]
  constructor
  · intro h a b e
    exact sub_eq_zero.mp (P.eq_zero_of_eval_eq_zero _ (h (a-b) (by rw [map_sub, e, sub_self])))
  · intro h a ha u
    rw [h (ha.trans (map_zero _).symm), map_zero]

end AffineProbe.IsChart

end OAI.NumberTheory.Transcendence.PeriodSystems
