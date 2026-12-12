module

public import OAI.NumberTheory.Vojta.Geometry.Counting.LocalProperties
public import OAI.NumberTheory.Vojta.Geometry.Counting.TruncatedCount
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
import OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Compactification
import OAI.NumberTheory.Transcendence.Geo.Limit.SNC
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Existence of proper models

For `X` proper integral over a number field `K`, spread it out as a
separated scheme of finite type over the ring of integers. Embed that
in a proper scheme by Nagata compactification; then take the schematic
closure of `X`. This gives an integral proper model.

Base change then supplies counting models over rings of S-integers.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField Filter
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {F : Type} [Field F] [NumberField F]

namespace Model

open OAI.NumberTheory.Transcendence.Spread

/-- Spread the underlying separated scheme. -/
lemma spread (π : X ⟶ Sp K) [IsSFT π] :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ Sp (𝓞 K)), IsSFT p ∧
      ∃ j, IsPullback j π p (Sp.map (algebraMap (𝓞 K) K)) := by
  let T := (RingTower.factorial (𝓞 K) K).spec
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsFP (show X ⟶ T.obj ⊤ from π) := (⟨⟩ : IsFP π)
  obtain ⟨i, hi, h⟩ := (Tower.descendsWith_of_spreads (X := T) @IsSeparated (f := π)
    (inferInstance : IsSeparated π)).exists_stage
  lift i to ℕ using hi
  let A := Localization.Away (i.factorial : 𝓞 K)
  let φ : A →+* K :=
    IsLocalization.Away.lift _ (RingTower.factorial_unit (𝓞 K) K i)
  obtain ⟨Y, p, j, hp, pb, hsep⟩ :
      ∃ (Y : Scheme.{0}) (p : Y ⟶ Sp A), ∃ j, IsFP p ∧
        IsPullback j π p (Sp.map φ) ∧ IsSeparated p := h
  let u := Sp.map (algebraMap (𝓞 K) A)
  have : IsOpenImmersion u := IsOpenImmersion.of_isLocalization (i.factorial : 𝓞 K)
  refine ⟨Y, p ≫ u, ⟨⟩, j, ?_⟩
  suffices sq : IsPullback (Sp.map φ) (𝟙 _) u (Sp.map (algebraMap (𝓞 K) K)) by
    simpa only [Category.comp_id] using pb.paste_vert sq
  refine IsPullback.of_vert_isIso_mono ⟨?_⟩
  rw [Category.id_comp, ← Sp.map_comp]
  congr 1
  exact RingHom.ext fun _ => IsLocalization.Away.lift_eq _ (RingTower.factorial_unit (𝓞 K) K i) _

/-- Closure step: it suffices to pre-immerse `X` over a
qc flat preimmersion of bases into a proper scheme. -/
lemma of_preimmersion {S T P : Scheme.{0}}
    (π : X ⟶ S) [IsIntegral X] [IsProper π]
    (u : S ⟶ T) [IsPreimmersion u] [Flat u] [QuasiCompact u]
    (q : P ⟶ T) [IsProper q]
    (f : X ⟶ P) [IsPreimmersion f] (e : f ≫ q = π ≫ u) :
    ∃ (Z : Scheme.{0}) (_ : IsIntegral Z) (p : Z ⟶ T),
      IsProper p ∧ ∃ j, IsPullback j π p u ∧ ∃ k, j ≫ k = f := by
  have : QuasiCompact (f ≫ q) := by rw [e]; infer_instance
  have := QuasiCompact.of_comp f q
  refine ⟨_, isIntegral_image f, f.imageι ≫ q, inferInstance, _,
    f.isPullback_toImage_of_lift_closed π q u e ?_, f.imageι, by simp⟩
  let g := pullback.lift f π e
  have : IsProper (g ≫ pullback.snd q u) := by
    unfold g
    rw [pullback.lift_snd]; infer_instance
  have : IsPreimmersion (g ≫ pullback.fst q u) := by
    unfold g
    rw [pullback.lift_fst]; infer_instance
  have := IsProper.of_comp g (pullback.snd q u)
  have := IsPreimmersion.of_comp g (pullback.fst q u)
  exact .of_isPreimmersion g g.isClosedMap.isClosed_range

open OAI.NumberTheory.Transcendence.PeriodRelations in
lemma pack {S Y : Scheme.{0}} [IsAffine S] (p : Y ⟶ S) [IsSFT p] :
    ∃ (P : Scheme.{0}) (q : P ⟶ S), IsProper q ∧
      ∃ i, IsOpenImmersion i ∧ i ≫ q = p := by
  let := Nagata.assemblyStep
  obtain ⟨⟨M⟩⟩ := Nagata.compactifiable (SFT.mk Y p)
  exact ⟨_, M.P.π, M.proper, M.j.hom, M.pair.openImm, M.j.over⟩

local notation "gen" => Sp.map (algebraMap (𝓞 K) K)

local instance : IsPreimmersion gen :=
  IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 K))

public lemma preimmerse (π : X ⟶ Sp K) [IsSFT π] :
    ∃ (P : Scheme.{0}) (q : P ⟶ Sp (𝓞 K)), IsProper q ∧
      ∃ f, IsPreimmersion f ∧ f ≫ q = π ≫ gen := by
  obtain ⟨Y, p, hp, j, pb⟩ := spread π
  obtain ⟨P, q, hq, i, hi, hi'⟩ := pack p
  have : IsPreimmersion j :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion) pb.flip inferInstance
  exact ⟨P, q, hq, j ≫ i, inferInstance, by rw [Category.assoc, hi', pb.w]⟩

public lemma takeClosure {P : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProper π] [IsIntegral X]
    (q : P ⟶ Sp (𝓞 K)) [IsProper q] (f : X ⟶ P) [IsPreimmersion f]
    (e : f ≫ q = π ≫ gen) :
    ∃ (Z : Scheme.{0}) (_ : IsIntegral Z) (p : Z ⟶ Sp (𝓞 K)),
      IsProper p ∧ ∃ j, IsPullback j π p gen ∧ ∃ k, j ≫ k = f := by
  have : Flat gen := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  exact of_preimmersion π gen q f e

lemma proper_models : ProperModelExists := by
  intro K _ _ X π _ _
  have : IsSFT π := ⟨⟩
  obtain ⟨P, q, hq, f, hf, e⟩ := preimmerse π
  obtain ⟨Z, hZ, p, hp, j, pb, -⟩ := takeClosure π q f e
  exact ⟨Z, hZ, p, hp, j, pb⟩

lemma flat_affine {A : CommRingCat.{0}} (p : Spec A ⟶ Sp (𝓞 K))
    [IsDominant p] [IsIntegral (Spec A)] : Flat p := by
  have : IsDomain A := (affine_isIntegral_iff _).mp inferInstance
  obtain ⟨f, rfl⟩ := Spec.map_surjective p
  let φ : 𝓞 K →+* A := f.hom
  have h : DenseRange (PrimeSpectrum.comap φ) := (Spec.map f).denseRange
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, nilradical_eq_zero, Ideal.zero_eq_bot,
    le_bot_iff, ← RingHom.injective_iff_ker_eq_bot] at h
  let := φ.toAlgebra
  have : Module.IsTorsionFree (𝓞 K) A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr h
  exact Flat.SpecMap_iff.mpr (inferInstanceAs (Module.Flat (𝓞 K) A))

lemma flat (p : X ⟶ Sp (𝓞 K)) [IsIntegral X] [IsDominant p] : Flat p := by
  have : IsZariskiLocalAtSource (@Flat.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat) (Q := RingHom.Flat)
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) X.affineCover).mpr fun i => ?_
  rcases isEmpty_or_nonempty (X.affineCover.X i) with h|h
  · exact Flat.of_stalkMap _ (fun x => isEmptyElim x)
  let g := X.affineCover.f i
  have : IsDominant g := ⟨g.opensRange.isOpen.dense (Set.range_nonempty _)⟩
  have := isIntegral_of_isOpenImmersion g
  have hgp : IsDominant (g ≫ p) := by infer_instance
  exact @flat_affine _ _ _ _ (g ≫ p) hgp this

lemma flat_pb {Y : Scheme.{0}} [Nonempty X] [IsIntegral Y]
    (π : X ⟶ Sp K) (p : Y ⟶ Sp (𝓞 K)) (j : X ⟶ Y)
    (pb : IsPullback j π p (Sp.map (algebraMap (𝓞 K) K))) :
    Flat p := by
  have s : Function.Surjective π := fun _ => ⟨Classical.ofNonempty, Subsingleton.elim _ _⟩
  have : IsDominant π := ⟨s.denseRange⟩
  have := dominant_Sp _ (IsFractionRing.injective (𝓞 K) K)
  have : IsDominant (j ≫ p) := by rw [pb.w]; infer_instance
  have := IsDominant.of_comp j p
  exact flat p

lemma integral (M : ReductionModel π) [IsIntegral X] [Flat M.model] :
    IsIntegral M.Y := by
  let f := Sp.map (countingBase M.S).val.toRingHom
  have : IsDominant f := dominant_Sp _ Subtype.val_injective
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  have := IsSchemeTheoreticallyDominant.of_isPullback M.pb.flip
  have : QuasiCompact M.j :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) M.pb.flip inferInstance
  exact isIntegral_of_schemeDominant M.j

lemma strict_model (models : ProperModelExists)
    (π : X ⟶ Sp K) [IsProper π] [IsIntegral X] (S : Finset (FinPlace K)) :
    ∃ M : ReductionModel π, M.S = S ∧ Flat M.model ∧ IsIntegral M.Y := by
  obtain ⟨Y, hY, p, hp, j, pb⟩ := models π
  let u := Sp.map (countingBase S).val.toRingHom
  let a := Sp.map (algebraMap (𝓞 K) (countingBase S))
  have e : u ≫ a = Sp.map (algebraMap (𝓞 K) K) := by
    rw [← Sp.map_comp]
    rfl
  have w : j ≫ p = (π ≫ u) ≫ a := by rw [Category.assoc, e, pb.w]
  let M : ReductionModel π :=
    ⟨S, _, pullback.snd p a, inferInstance, pullback.lift _ _ w, by
      refine IsPullback.of_right ?_ (pullback.lift_snd ..) (IsPullback.of_hasPullback p a)
      rwa [pullback.lift_fst, e]⟩
  have := flat_pb π p j pb
  have h : Flat M.model := inferInstanceAs (Flat (pullback.snd p a))
  exact ⟨M, rfl, h, integral M⟩

lemma localization (w : FinPlace F) :
    ∃ _ : Algebra (𝓞 F) (finRing w),
      IsScalarTower (𝓞 F) (finRing w) F ∧
      IsLocalization.AtPrime (finRing w) w.asIdeal := by
  unfold finRing
  rw [← w.valuationSubringAtPrime_eq_valuationSubring]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

lemma residue (w : FinPlace F) :
    Finite (IsLocalRing.ResidueField (finRing w)) ∧
    w.asIdeal.absNorm = Nat.card (IsLocalRing.ResidueField (finRing w)) := by
  obtain ⟨_, -, h⟩ := localization w
  let e : (𝓞 F ⧸ w.asIdeal) ≃ IsLocalRing.ResidueField (finRing w) :=
    (Equiv.ofBijective _ w.asIdeal.bijective_algebraMap_quotient_residueField).trans
      (IsLocalRing.ResidueField.mapEquiv (IsLocalization.algEquiv w.asIdeal.primeCompl
        (Localization.AtPrime _) _).toRingEquiv).toEquiv
  have := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  exact ⟨Finite.of_equiv _ e, Nat.card_congr e⟩

end Model

public theorem properModelExists : ProperModelExists :=
  Model.proper_models

public theorem countCertificate : CountCertificate where
  localization := Model.localization
  residue := Model.residue
  strict_model := Model.strict_model properModelExists
  flat := Model.flat_pb

end OAI.NumberTheory.Vojta.Geometry
