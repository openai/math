module

public import OAI.NumberTheory.Vojta.Geometry.Lang.FinitenessCriterion
import OAI.NumberTheory.Transcendence.Geo.Point.Density
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Restricting to a subvariety

Admissibility of a set of points restricts to a subvariety: we just
restrict the auxiliary model by taking a closure.
And the exceptional set for the subvariety is contained in the
exceptional set for the ambient variety.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry.Lang

variable {K : Type} [Field K] {X W : Scheme.{0}}

private lemma closure_square {F M T : Scheme.{0}}
    (i : F ⟶ M) [Flat i] [Mono i] [QuasiCompact i]
    (l : T ⟶ F) [IsClosedImmersion l] :
    IsPullback (l ≫ i).toImage l (l ≫ i).imageι i := by
  suffices IsPullback (l ≫ i).toImage l ((l ≫ i).imageι ≫ 𝟙 M) i by simpa
  refine (l ≫ i).isPullback_toImage_of_lift_closed l (𝟙 M) i
    (Category.comp_id _) ?_
  let z := pullback.lift (l ≫ i) l (Category.comp_id _)
    (f := 𝟙 M) (g := i)
  have : IsClosedImmersion (z ≫ pullback.snd _ _) := by
    rw [show z ≫ pullback.snd _ _ = l from pullback.lift_snd ..]
    infer_instance
  exact IsClosedImmersion.of_comp z (pullback.snd _ _)

public lemma Admissible.restrict {p : X ⟶ Sp K} {D : Set X} {P : Set (Sp K ⟶ X)}
    (hP : Admissible p D P)
    (k : W ⟶ X) [IsClosedImmersion k] :
    Admissible (k ≫ p) (k ⁻¹' D) {x | x ≫ k ∈ P} := by
  constructor
  · intro x hx
    rw [← Category.assoc]
    exact hP.rational _ hx
  obtain h | ⟨A, _, _, _, _, M, m, _, _, F, i, v, sq, avoid, lift⟩ := hP.integral
  · left
    rw [h]
    rfl
  right
  let η := Sp.map (algebraMap A K)
  have : IsPreimmersion η := .of_isLocalization (nonZeroDivisors A)
  have : Flat η := HasRingHomProperty.Spec_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (nonZeroDivisors A)))
  have : IsSchemeTheoreticallyDominant η :=
    dense_specMap _ (IsFractionRing.injective A K)
  have : Mono i := sq.mono_fst_of_mono
  have : Flat i := MorphismProperty.of_isPullback (P := @Flat) sq.flip ‹Flat η›
  have : QuasiCompact i := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip
    (inferInstanceAs (QuasiCompact η))
  let l := pullback.fst v k
  let v' := pullback.snd v k
  have comm : l ≫ v = v' ≫ k := pullback.condition
  let t := l ≫ i
  refine ⟨A, ‹_›, ‹_›, ‹_›, ‹_›, t.image, t.imageι ≫ m, inferInstance, inferInstance,
    _, t.toImage, v', ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← comm, Category.assoc]
    exact (closure_square i l).paste_vert sq
  · intro z
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← comm]
    exact avoid (l z)
  · intro x hx
    obtain ⟨s, y, sm, yi, yv⟩ := lift (x ≫ k) hx
    let z := pullback.lift y x yv
    have zl : z ≫ l = y := pullback.lift_fst ..
    obtain ⟨s', hs'⟩ := IsSchemeTheoreticallyDominant.exists_lift
      η s (z ≫ t.toImage) t.imageι (by
        rw [Category.assoc, t.toImage_imageι]
        change η ≫ s = z ≫ l ≫ i
        rw [← Category.assoc, zl, yi])
    refine ⟨s', z, by rw [← Category.assoc, hs', sm], ?_, pullback.lift_snd ..⟩
    rw [← cancel_mono t.imageι, Category.assoc, t.toImage_imageι, Category.assoc, hs']
    change z ≫ l ≫ i = _
    rw [← Category.assoc, zl, yi]

private lemma bad_mono (p : X ⟶ Sp K) (D : Set X) (k : W ⟶ X)
    [IsClosedImmersion k] :
    badUnion (k ≫ p) (k ⁻¹' D) ⊆ k ⁻¹' badUnion p D := by
  rintro x (h | ⟨Y, _, _, i, _, nd, bad, y, rfl⟩)
  · exact .inl h
  · exact .inr ⟨Y, ‹_›, ‹_›, i ≫ k, inferInstance, nd, by rw [Category.assoc]; exact bad,
      y, rfl⟩

public lemma exceptional_mono (p : X ⟶ Sp K) (D : Set X) (k : W ⟶ X)
    [IsClosedImmersion k] :
    exceptional (k ≫ p) (k ⁻¹' D) ⊆ k ⁻¹' exceptional p D := by
  have sq : IsPullback (geomProj p) (geomπ p) p (geomBase K) := .of_hasPullback ..
  have sq' : IsPullback (geomProj (k ≫ p)) (geomπ (k ≫ p)) (k ≫ p) (geomBase K) :=
    .of_hasPullback ..
  let l := sq.lift (geomProj (k ≫ p) ≫ k) (geomπ (k ≫ p)) (by rw [Category.assoc, sq'.w])
  have l₁ : l ≫ geomProj p = geomProj (k ≫ p) ≫ k := sq.lift_fst ..
  have l₂ : l ≫ geomπ p = geomπ (k ≫ p) := sq.lift_snd ..
  have sqL : IsPullback l (geomProj (k ≫ p)) (geomProj p) k :=
    .of_right (by rw [l₂]; exact sq'.flip) l₁ sq.flip
  have : IsClosedImmersion l :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sqL.flip inferInstance
  rintro _ ⟨y, hy, rfl⟩
  rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← l₁]
  refine ⟨l y, bad_mono _ _ l ?_, rfl⟩
  rw [l₂, show l ⁻¹' (geomProj p ⁻¹' D) = (l ≫ geomProj p) ⁻¹' D from rfl, l₁]
  exact hy

public lemma general_of_notMem_exceptional
    (p : X ⟶ Sp K) [GeometricallyIntegral p] [Nontrivial X] (D : Set X)
    {x : X} (hx : x ∉ exceptional p D) :
    D ≠ Set.univ ∧ GeomLogGeneral p D := by
  have sq : IsPullback (geomProj p) (geomπ p) p (geomBase K) := .of_hasPullback ..
  have : Surjective (geomBase K) := ⟨Function.surjective_to_subsingleton _⟩
  have : Surjective (geomProj p) :=
    MorphismProperty.of_isPullback (P := @Surjective) sq.flip ‹_›
  have : Nontrivial (geom p) := (geomProj p).surjective.nontrivial
  have : IsIntegral (geom p) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ sq
  obtain ⟨y, rfl⟩ := (geomProj p).surjective x
  have hy : y ∉ badUnion (geomπ p) (geomProj p ⁻¹' D) := fun h => hx ⟨y, h, rfl⟩
  have hD : geomProj p ⁻¹' D ≠ Set.univ := fun h => hy (.inl (by rw [h]; trivial))
  constructor
  · exact fun h => hD (by rw [h]; rfl)
  by_contra h
  exact hy (.inr ⟨_, ‹_›, ‹_›, 𝟙 (geom p), inferInstance, hD,
    by rw [Category.id_comp]; exact h, y, rfl⟩)

end OAI.NumberTheory.Vojta.Geometry.Lang
