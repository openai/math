module

public import OAI.NumberTheory.Vojta.Geometry.Lang.IntegralSections
public import OAI.NumberTheory.Vojta.Geometry.Lang.FinitenessCriterion
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.Properties
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated

/-!
# Theorem C from Lang finiteness

This reduction passes to K' (using compatibility of the exceptional locus
with extension), then exhibits both sets of points as admissible; in the
second part, separatedness ensures the point determines the whole section.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry.Lang

variable {K : Type} [Field K] {X : Scheme.{0}}

private lemma finite_sections (fin : Finiteness K)
    (p : X ⟶ Sp K) [IsProjective p] {D : Set X} (hD : IsClosed D)
    {A : Type} [CommRing A] [Algebra.FiniteType ℤ A] [Algebra A K] [IsFractionRing A K]
    {M : Scheme.{0}} (m : M ⟶ Sp A) [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m]
    (v : pullback m (Sp.map (algebraMap A K)) ⟶ X) [Mono v]
    (vp : v ≫ p = pullback.snd _ _)
    (avoid : ∀ z, v z ∉ D) {T : Set (sectionsOf m)}
    (h : ∀ s ∈ T, ∀ z, (sectionBC s _ ≫ v) z ∉ exceptional p D) :
    T.Finite := by
  let η := Sp.map (algebraMap A K)
  let f (s : sectionsOf m) := sectionBC s η ≫ v
  have fst (s : sectionsOf m) :
      sectionBC s η ≫ pullback.fst _ _ = η ≫ s.val := pullback.lift_fst ..
  have adm : Admissible p D (f '' T) := by
    constructor
    · rintro _ ⟨s, -, rfl⟩
      rw [show f s = sectionBC s η ≫ v from rfl, Category.assoc, vp]
      exact pullback.lift_snd ..
    · right
      refine ⟨A, ‹_›, ‹_›, ‹_›, ‹_›, M, m, ‹_›, ‹_›, _, pullback.fst _ _, v,
        by rw [vp]; exact .of_hasPullback .., avoid, ?_⟩
      rintro _ ⟨s, -, rfl⟩
      exact ⟨s.val, sectionBC s η, s.property, fst s, rfl⟩
  refine (fin p hD adm (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)).of_finite_image ?_
  intro s _ t _ he
  have inj := IsFractionRing.injective A K
  have := Function.Injective.isDomain _ inj
  have : IsDominant η := dominant_Sp _ inj
  refine Subtype.ext (ext_of_isDominant_of_isSeparated m (s.property.trans t.property.symm) η ?_)
  rw [← fst, ← fst, (cancel_mono v).mp he]

public lemma integralPointFiniteness (exc : ExceptionalLocusTheorem)
    (fin : ∀ (K : Type) [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K], Finiteness K) :
    IntegralFinitenessTheorem := by
  intro K _ _ fg X p _ _ D hD nd gt K' _ _ fg' good incl
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap K K').injective
  have := IntermediateField.fg_top_iff.mp fg
  have := IntermediateField.fg_top_iff.mp fg'
  have := Algebra.EssFiniteType.comp ℚ K K'
  let X' := pullback p incl
  let p' : X' ⟶ Sp K' := pullback.snd _ _
  let r : X' ⟶ X := pullback.fst _ _
  have sq : IsPullback r p' p incl := .of_hasPullback ..
  have : IsProjective p' := .of_isPullback sq ‹_›
  have bc := ((exc p hD nd).props gt).baseChange sq
  have hD' : IsClosed (r ⁻¹' D) := hD.preimage r.continuous
  constructor
  · intro h
    let P := { x : Sp K' ⟶ X' | x ≫ p' = 𝟙 _ ∧ ∀ z, x z ∉ exceptional p' (r ⁻¹' D)}
    have finite : P.Finite :=
      fin K' p' hD' ⟨fun _ hx => hx.1, .inl (by rw [h]; rfl)⟩ (fun _ hx => hx.2)
    refine (finite.image (· ≫ r)).subset ?_
    rintro x ⟨xp, hg⟩
    let y := sq.lift x (𝟙 _) (by rw [xp, Category.id_comp])
    have yr : y ≫ r = x := sq.lift_fst ..
    refine ⟨y, ⟨sq.lift_snd .., ?_⟩, yr⟩
    intro z
    rw [← bc, Set.mem_preimage, ← Scheme.Hom.comp_apply, yr]
    exact hg ⟨z, rfl⟩
  · intro A _ _ _ _ M m _ _ _ generic W e he
    let i := pullback.fst (W.ι ≫ p) incl ≫ W.ι
    let j := pullback.snd (W.ι ≫ p) incl
    let l := sq.lift i j (by unfold i; rw [Category.assoc]; exact pullback.condition)
    have lr : l ≫ r = i := sq.lift_fst ..
    have lp : l ≫ p' = j := sq.lift_snd ..
    have : Mono l := by
      constructor
      intro Z a b hab
      apply pullback.hom_ext
      · rw [← cancel_mono W.ι, Category.assoc, Category.assoc]
        change a ≫ i = b ≫ i
        rw [← lr, ← Category.assoc, hab, Category.assoc]
      · change a ≫ j = b ≫ j
        rw [← lp, ← Category.assoc, hab, Category.assoc]
    refine finite_sections (fin K') p' hD' m (e.hom ≫ l)
      (by rw [Category.assoc, lp]; exact he) ?_ ?_
    · intro z
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, Category.assoc, lr]
      exact (pullback.fst (W.ι ≫ p) incl (e.hom z)).property
    · intro s hs z
      rw [← bc, Set.mem_preimage, ← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, lr]
      exact hs ⟨z, rfl⟩

end OAI.NumberTheory.Vojta.Geometry.Lang
