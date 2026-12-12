module

public import OAI.NumberTheory.Vojta.Statements
import OAI.NumberTheory.Vojta.Comparison.WeilHeight
import OAI.NumberTheory.Vojta.Comparison.Projective
import OAI.NumberTheory.Vojta.Geometry.HeightAndFiniteness
import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria
import OAI.NumberTheory.Vojta.Geometry.NoetherianInduction
import OAI.NumberTheory.Vojta.Geometry.Lang.GenericPoints
import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting

/-! # Truncated Vojta inequalities and strong Bombieri–Lang -/

namespace OAI.NumberTheory.Vojta

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Comparison
open scoped Classical

/-- The geometric, metric, and arithmetic properties of the objects in the three theorems. -/
public theorem geometric_and_arithmetic_setup : Setup where
  variety := variety
  arithmetic := arithmetic
  projective π h := by
    have := (projective_iff π).mp h
    exact projective π
  line := lineFacts
  fibre := fibreFacts
  subvariety := Geometry.exists_closed_subvar
  transport := by
    intro k _ _ X Y Y' V π D hD i j _ _ _ _ h f hf
    obtain ⟨g, hg, rg⟩ := Geometry.Resolves.transport h
      ((resolution_iff (hD.preimage i.continuous)).mp hf)
    exact ⟨g, hg, (resolution_iff (hD.preimage j.continuous)).mpr rg⟩
  residue := Geometry.heightCertificate.count_certificate.residue
  localization := Geometry.heightCertificate.count_certificate.localization
  uniformizer := uniformizer
  arch := arch
  points_open := Geometry.Lang.points_open
  generic_point := Geometry.Lang.generic_is_point

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

/-- Theorem A. The truncated Vojta bound in bounded degree holds off a proper closed set. -/
public theorem truncated_height_inequality :
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h_KD h_A : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ r →
          h_KD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * h_A x + C := by
  intro K _ _ X π _ _ _ D hD A hA b M r hr ε hε
  obtain ⟨L, hL⟩ := isLine_iff_exists_representation.mp hA
  obtain ⟨Z, cl, ne, sub, bound⟩ :=
    Geometry.truncatedInequality π _ ((normalCrossings_iff π D).mp hD).1 L
      ((hL.big_iff π).mp b) (model M) r hr ε hε
  refine ⟨Z, cl, ne, sub, fun f g hf hg => ?_⟩
  obtain ⟨c, hc⟩ := bound _ _ ((represents_logCanonicalBundle π hD).weil.mp hf) (hL.weil.mp hg)
  refine ⟨c, fun x P => ?_⟩
  rw [(fieldOfDefinition_subsingleton x).elim P (field x), count_eq]
  exact hc (points x)

/-- Theorem B. Every positive slope below the geometric threshold gives a height bound
on the complement of the exceptional locus. -/
public theorem height_bound_on_open :
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K)
    (_ : Projective π) [GeometricallyIntegral π] (_ : 0 < topologicalKrullDim X)
    (D : Set X) (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : Pair π D)
    (H : X.Modules) (_ : IsLine H) (_ : Ample H)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r)
    (c : ℝ) (_ : 0 < c) (_ : c < slopeThreshold π D H)
    (h_H : AlgPt π → ℝ) (_ : Weil H h_H),
    ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
      supp x.val ∉ E π D → Module.finrank K P.F ≤ r →
      c * h_H x ≤ normalizedLogDiscriminant P.F + count M D P.desc + C := by
  intro K _ _ X π hp _ d D cl ne pair H l a M r hr c hc lt f hf
  obtain ⟨L, h⟩ := isLine_iff_exists_representation.mp l
  have := (projective_iff π).mp hp
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  rw [slopeThreshold_eq π cl h] at lt
  obtain ⟨C, hC⟩ :=
    Geometry.openHeightBound π d D cl ne ((logGeneralTypePair_iff π cl).mp pair) L
      (h.ample_iff.mp a) (model M) r hr c hc lt _ (h.weil.mp hf)
  refine ⟨C, fun x P => ?_⟩
  rw [(fieldOfDefinition_subsingleton x).elim P (field x), count_eq, exceptionalLocus_eq π cl]
  exact hC (points x)

/-- Theorem C. Finiteness of points for empty boundary and of integral sections on the
geometric open over finitely generated fields of characteristic zero. -/
public theorem strong_bombieri_lang :
  ∀ {K : Type} [Field K] [CharZero K] (_ : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} (π : X ⟶ sp K) [GeometricallyIntegral π] (_ : Projective π)
    (D : Set X) (hD : IsClosed D) (_ : D ≠ Set.univ) (_ : Pair π D)
    {K' : Type} [Field K'] [Algebra K K'] (_ : (⊤ : IntermediateField K K').FG),
    let good := (E π D)ᶜ
    let incl := spMap (algebraMap K K')
    -- (i)
    (D = ∅ → Set.Finite {x : sp K' ⟶ X | x ≫ π = incl ∧ Set.range x ⊆ good}) ∧
    -- (ii)
    ∀ {A : Type} [CommRing A] [Algebra.FiniteType ℤ A] [Algebra A K'] [IsFractionRing A K']
      {M : Scheme.{0}} (m : M ⟶ sp A) [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m],
      let generic := spMap (algebraMap A K')
      let W : X.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
      ∀ (e : pullback m generic ≅ pullback (W.ι ≫ π) incl),
        e.hom ≫ pullback.snd _ _ = pullback.snd _ _ →
        Set.Finite {s : sectionsOf m |
          Set.range (sectionBC s generic ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) ⊆ good} := by
  intro K _ _ hK X π _ hp D h h' pair K' _ _ hK'
  have := (projective_iff π).mp hp
  rw [exceptionalLocus_eq π h]
  exact Geometry.integralFiniteness hK π D h h' ((logGeneralTypePair_iff π h).mp pair) hK'

end OAI.NumberTheory.Vojta
