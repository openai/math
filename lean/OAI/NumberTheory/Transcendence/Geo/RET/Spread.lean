module

public import OAI.NumberTheory.Transcendence.Geo.Spread.Unif
public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.Geo.Limit.Local
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Spreading a marked cover

We prepare the induction step for finite Riemann existence. Over a
fraction-field algebraic closure we will have a pointed finite étale cover.
Here we show how to spread it to a connected finite étale extension of an
affine open of the base. Also record the generic spreading of finiteness.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter

namespace OAI.NumberTheory.Transcendence.Spread

set_option backward.isDefEq.respectTransparency false in
/-- Finiteness spreads. Reduce to affine base, where it is
affineness plus projectivity. -/
public lemma spreads_finite : Spreads @IsFinite.{0} :=
  Tower.spreads_of_target (by
    intro I _ _ _ _ X S _ _ g hg hl hp ha
    have hf i : LocallyOfFinitePresentation (g i) := by infer_instance
    filter_upwards [hg.spread @IsAffineHom hf inferInstance,
      hg.spread @IsProjective hf (IsProjective.of_finite _)] with i h₁ h₂
    exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨IsProjective.isProper _, h₁⟩)

attribute [local instance] spreads_finite

-- Same pattern as `algBase` and `algBase_natural` in Geo/Spread/Along.
open RingTower

private theorem fixedBase_via_bot
    {I : Type} [Preorder I] [OrderBot I] (S : Tower (WithTop I))
    {B : Scheme} (b : ∀ i, S.obj i ⟶ B)
    (hb : ∀ i, S.map bot_le ≫ b ⊥ = b i)
    (c : I) :
    FixedBase S (fun i : Scope c => b i.idx) := by
  intro i j h
  dsimp only
  rw [← hb i.idx, ← Category.assoc, S.map_comp, hb]

variable {R : Type} [CommRing R]

section

variable (D : Submonoid R) (A : Type) [CommRing A] [Algebra R A] [IsLocalization D A]

private def locBase (i : WithTop (Denom D)) :
    (localize D A).spec.obj i ⟶ Sp R :=
  WithTop.recTopCoe (Sp.map (algebraMap R A))
    (fun d => Sp.map (algebraMap R (Localization.Away d.val))) i

private lemma fixedBase_loc (c) :
    FixedBase (localize D A).spec (fun i : Scope c => locBase D A i.idx) := by
  apply fixedBase_via_bot
  intro i
  induction i using WithTop.recTopCoe <;>
    refine ((Sp.map_comp ..).symm.trans ?_)
  all_goals rw [IsLocalization.Away.lift_comp]; rfl

public lemma shrink_finite_etale (X : SFT (Sp R)) (fp : IsFP X.π)
    (hf : IsFinite (X.baseChange (Sp.map (algebraMap R A))).π)
    (he : Etale (X.baseChange (Sp.map (algebraMap R A))).π) :
    ∃ d ∈ D,
      let f := (X.baseChange (Sp.map (algebraMap R (Localization.Away d)))).π
      IsFinite f ∧ Etale f := by
  let u := (fixedBase_loc D A ⊥).baseChange X fp
  have h := ((u.spread @IsFinite hf).and (u.spread @Etale he)).from_scope
  obtain ⟨d, hd, h⟩ := h.exists
  exact ⟨d.val, d.property, h ⊥⟩

end

variable {F : Type} [Field F] [Algebra R F]

open Algebra

private lemma adjoin_pullback (D : Submonoid R)
    (A : Type) [CommRing A] [Algebra R A] [IsLocalization D A]
    [Algebra A F] [IsScalarTower R A F]
    (s : Set F) :
    ∃ i, IsPullback i (Sp.map (algebraMap A (adjoin A s)))
      (Sp.map (algebraMap R (adjoin R s))) (Sp.map (algebraMap R A)) := by
  let X := adjoin R s
  let Y := adjoin A s
  have h : X ≤ Y.restrictScalars R := adjoin_le subset_adjoin
  let f := Subalgebra.inclusion h
  let : Algebra X Y := f.toRingHom.toAlgebra
  have hw (d) : algebraMap X Y (algebraMap R X d) =
      algebraMap A Y (algebraMap R A d) :=
    Subtype.ext (IsScalarTower.algebraMap_apply R A F d)
  have : IsLocalization (D.map (algebraMap R X)) Y := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, d, hd, rfl⟩
      dsimp only
      rw [hw]
      exact (IsLocalization.map_units A (⟨d, hd⟩ : D)).map (algebraMap A Y)
    · intro z
      obtain ⟨d, hd⟩ := multiple_mem_adjoin_of_mem_localization_adjoin D A s _ z.property
      refine ⟨(⟨_, hd⟩, ⟨_, d, d.property, rfl⟩), Subtype.ext ?_⟩
      exact (mul_comm z.val (algebraMap R F d.val)).trans (Algebra.smul_def d.val z.val).symm
    · intro x y e
      have he : x = y := Subalgebra.inclusion_injective h e
      subst x
      exact ⟨1, rfl⟩
  have p := CommRingCat.isPushout_of_isLocalization (algebraMap R X)
    (algebraMap A Y) (RingHom.ext fun d => (hw d).symm) D
  have q := isPullback_SpecMap_of_isPushout _ _ _ _ p
  exact ⟨Sp.map (algebraMap X Y), q⟩

private lemma field_finite_etale (K L : Type) [Field K] [Field L] [Algebra K L]
    [CharZero K] [Algebra.FiniteType K L] :
    IsFinite (Sp.map (algebraMap K L)) ∧ AlgebraicGeometry.Etale (Sp.map (algebraMap K L)) := by
  have := finite_of_finite_type_of_isJacobsonRing K L
  refine ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr this),
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr ?_)⟩
  have := Algebra.FormallyEtale.of_isSeparable K L
  exact { finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }

private lemma transport_pb (P : MorphismProperty Scheme.{0}) [P.RespectsIso]
    {S T : Scheme} (X : SFT S) (f : T ⟶ S)
    {Z : Scheme} {i : Z ⟶ X.X} {g : Z ⟶ T} (h : IsPullback i g X.π f) :
    P (X.baseChange f).π ↔ P g := by
  rw [← h.isoPullback_hom_snd, P.cancel_left_of_respectsIso]
  rfl

open scoped nonZeroDivisors

private def GoodBase (Y : Subalgebra R F) : Prop :=
  ∃ (S : Scheme) (g : Sp Y ⟶ S) (i : S ⟶ Sp R),
    IsAffine S ∧ IsFinite g ∧ AlgebraicGeometry.Etale g ∧
    IsOpenImmersion i ∧ g ≫ i = Sp.map (algebraMap R Y)

variable [IsNoetherianRing R] (K : Type)
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Algebra K F] [IsScalarTower R K F] [Algebra.IsAlgebraic K F]

set_option backward.isDefEq.respectTransparency false in
include K in
private lemma exists_goodBase (s : Finset F) :
    ∃ Y : Subalgebra R F, (s : Set F) ⊆ Y ∧ Y.FG ∧ GoodBase Y := by
  let T := adjoin R (s : Set F)
  have : LocallyOfFinitePresentation (Sp.map (algebraMap R T)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp (finiteType_fg _ _ _)))
  let X := @SFT.mk _ _ (Sp.map (algebraMap R T)) .mk
  let L := adjoin K (s : Set F)
  let := L.isField_of_algebraic.toField
  have : Algebra.FiniteType K L := finiteType_fg _ _ _
  obtain ⟨hf, he⟩ := field_finite_etale K L
  obtain ⟨_, hp⟩ := adjoin_pullback R⁰ K (s : Set F)
  have fp : IsFP X.π := show IsFP (Sp.map _) from .mk
  obtain ⟨d, hd, h₁, h₂⟩ := shrink_finite_etale R⁰ K X fp
    ((transport_pb @IsFinite X _ hp).mpr hf)
    ((transport_pb @AlgebraicGeometry.Etale X _ hp).mpr he)
  have hu : IsUnit (algebraMap R F d) := by
    rw [IsScalarTower.algebraMap_apply R K F]
    exact (IsLocalization.map_units K (⟨d, hd⟩ : R⁰)).map _
  let A := Localization.Away d
  let : Algebra A F := (IsLocalization.Away.lift d hu).toAlgebra
  have : IsScalarTower R A F :=
    .of_algebraMap_eq (fun x => (IsLocalization.Away.lift_eq d hu x).symm)
  let Y := adjoin A (s : Set F)
  have : Algebra.FiniteType R Y := .trans (S := A) inferInstance (finiteType_fg _ _ _)
  obtain ⟨_, hq⟩ := adjoin_pullback (Submonoid.powers d) A (s : Set F)
  refine ⟨Y.restrictScalars R, subset_adjoin, (Subalgebra.fg_iff_finiteType _).mpr this,
    Sp A, Sp.map (algebraMap A Y), Sp.map (algebraMap R A),
    inferInstance, (transport_pb @IsFinite X _ hq).mp h₁,
    (transport_pb @AlgebraicGeometry.Etale X _ hq).mp h₂, ?_, ?_⟩
  · exact IsOpenImmersion.of_isLocalization d
  · exact ((Sp.map_comp ..).symm).trans (congrArg Sp.map (IsScalarTower.algebraMap_eq R A Y).symm)

include K in
private lemma frequently_goodBase :
    ∃ᶠ s : Finset F in atTop, GoodBase (adjoin R (s : Set F)) := by
  classical
  rw [frequently_atTop]
  intro s
  obtain ⟨Y, hs, ⟨t, ht⟩, h⟩ := exists_goodBase (R := R) K s
  refine ⟨s ∪ t, Finset.subset_union_left, ?_⟩
  rw [Finset.coe_union, adjoin_union, ht, sup_eq_right.mpr (adjoin_le hs)]
  exact h

open SFT

private lemma spread_pointed [BasicFacts.{0}]
    {I : Type} [Preorder I] [IsDirectedOrder I] {c : I}
    {S : Tower (WithTop I)} [S.Good]
    {V : ∀ i : Scope c, SFT (S.obj i.idx)} (UV : Unif S V)
    {C : SFT (S.obj ⊤)} (fp : IsFP C.π)
    (p : C ⟶ V ⊤) [IsFinite p.hom] [AlgebraicGeometry.Etale p.hom]
    (s : SFT.base _ ⟶ C) :
    From c fun d h =>
      let i : Scope c := Scope.of d h
      ∃ (D : SFT (S.obj i.idx)) (q : D ⟶ V i) (a : Cart (S.map (le_top : i.idx ≤ _)) C D),
        IsFinite q.hom ∧ AlgebraicGeometry.Etale q.hom ∧
        a.Comm (UV.cart (le_top : i ≤ _)) p q ∧ Nonempty (SFT.base _ ⟶ D) := by
  obtain ⟨e, he, D, ⟨UD⟩⟩ := (spread_obj_from S C fp c).exists
  obtain ⟨f, hf, ⟨q, hq⟩, ⟨t, _⟩⟩ := ((UD.spread_hom (UV.res he) p).and
    ((Unif.base S e).spread_hom UD s)).exists
  have h := ((hq.spread @IsFinite (inferInstanceAs (IsFinite p.hom))).and
    (hq.spread @AlgebraicGeometry.Etale (inferInstanceAs (AlgebraicGeometry.Etale p.hom)))).from_scope
  refine From.shift (he.trans hf) (h.mono fun d hd hh => ?_)
  let i : Scope f := Scope.of d hd
  obtain ⟨h₁, h₂⟩ := hh ⊥
  exact ⟨_, q.val i, (UD.res hf).cart (le_top : i ≤ _), h₁, h₂, hq.comm (le_top : i ≤ _), ⟨t.val i⟩⟩

private def fgBase (R F : Type) [CommRing R] [CommRing F] [Algebra R F]
    (i : WithTop (Finset F)) : (fg R F).spec.obj i ⟶ Sp R :=
  WithTop.recTopCoe (Sp.map (algebraMap R F))
    (fun s => Sp.map (algebraMap R (adjoin R (s : Set F)))) i

omit [IsNoetherianRing R] in
private lemma fixedBase_fg (c) :
    FixedBase (fg R F).spec (fun i : Scope c => fgBase R F i.idx) := by
  apply fixedBase_via_bot
  intro i
  induction i using WithTop.recTopCoe <;> exact (Sp.map_comp ..).symm

include K in
/-- Spread a marked finite étale cover over an algebraic extension of
a fraction field. The conclusion retains existence of markings rather
than their identity. -/
public lemma spread_marked [BasicFacts.{0}]
    (V : SFT (Sp R)) (C : SFT (Sp F))
    (p : C ⟶ V.baseChange (Sp.map (algebraMap R F)))
    [IsFinite p.hom] [AlgebraicGeometry.Etale p.hom] (s : SFT.base _ ⟶ C) :
    ∃ (A : Subalgebra R F)
      (S : Scheme) (g : Sp A ⟶ S) (i : S ⟶ Sp R)
      (D : SFT (Sp A)) (q : D ⟶ V.baseChange (Sp.map (algebraMap R A)))
      (a : Cart (Sp.map A.val.toRingHom) C D),
      A.FG ∧ IsAffine S ∧ IsFinite g ∧ AlgebraicGeometry.Etale g ∧
      IsOpenImmersion i ∧ g ≫ i = Sp.map (algebraMap R A) ∧
      IsFinite q.hom ∧ AlgebraicGeometry.Etale q.hom ∧
      a.hom ≫ q.hom ≫ (V.cart _).hom = p.hom ≫ (V.cart _).hom ∧ Nonempty (SFT.base _ ⟶ D) := by
  have hb := fixedBase_fg (R := R) (F := F) ⊥
  have fp : IsFP V.π := .mk
  have fp' : IsFP C.π := .mk
  have h := @spread_pointed _ _ _ _ _ _ _ _ (hb.baseChange V fp) C fp' p
    (inferInstanceAs (IsFinite p.hom)) (inferInstanceAs (AlgebraicGeometry.Etale p.hom)) s
  obtain ⟨d, good, hd⟩ := ((frequently_goodBase (R := R) K).and_eventually h.eventually).exists
  obtain ⟨S, g, i, hs, hg, hg', hi, hgi⟩ := good
  obtain ⟨D, q, a, hq, hq', ha, mark⟩ := hd bot_le
  refine ⟨_, S, g, i, D, q, a, ⟨d, rfl⟩, hs, hg, hg', hi, hgi, hq, hq', ?_, mark⟩
  have e := hb.unif_comp (fun _ => V.cart _) fp
    (le_top : (Scope.of d bot_le : Scope ⊥) ≤ _)
  erw [← Category.assoc, ← ha.eq, Category.assoc, e]
  rfl

end OAI.NumberTheory.Transcendence.Spread
