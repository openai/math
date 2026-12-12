module

public import OAI.NumberTheory.Vojta.Geometry.Numerical.SlopeBounds
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.Properties
import OAI.NumberTheory.Vojta.Geometry.Numerical.RationalEffectivity
import OAI.NumberTheory.Vojta.Geometry.Birational.BigPullback
import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SimpleCrossings

/-!
# Positivity and meaning of τ
-/

namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}

namespace Numerical

variable [IsAlgClosed k]

public theorem goodTau
    {π : X ⟶ Sp k} [IsProjective π] [IsIntegral X] [Nontrivial X]
    {D : Set X} (he : ExceptionalProperties π D) (h : LogGeneral π D)
    {H : X.Line} (ha : H.IsAmple) :
    GoodTau π D H (sInf (thresholds π D H)) := by
  have ne : (thresholds π D H).Nonempty := by
    obtain ⟨_, f, hf, _⟩ := h
    have hne : (𝟙 X) ⁻¹' badUnion π D ≠ Set.univ := by
      rw [← he.eq_badUnion]
      exact he.ne_univ
    exact ⟨_, X, inferInstance, inferInstance, 𝟙 X, inferInstance, hne,
      _, f, by rw [Category.id_comp]; exact hf, rfl⟩
  obtain ⟨n, hn, slope⟩ := he.slope ha
  have good {Y : Scheme.{0}} [IsIntegral Y] [Nontrivial Y] (i : Y ⟶ X)
      [IsClosedImmersion i] (hne : i ⁻¹' badUnion π D ≠ Set.univ)
      {V : Scheme.{0}} (f : V ⟶ Y) (hf : Resolves (i ≫ π) (i ⁻¹' D) f) :
      let L := logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D)
      let H' := (f ≫ i).lineMap H
      (1 : ℝ)/n ≤ pseudoeffectiveThreshold L H' ∧ GoodThreshold L H' := by
    have := IsProjective.isProper π
    have := QuasiCompact.compactSpace_of_compactSpace (i ≫ π)
    have := LocallyOfFiniteType.isLocallyNoetherian (i ≫ π)
    have := hf.integral
    have := hf.projective
    have := IsProjective.isProper (f ≫ i ≫ π)
    have := IsProper.of_comp f (i ≫ π)
    have := hf.birat.surjective
    have := f.surjective.nontrivial
    rw [← Category.assoc]
    have : IsProjective ((f ≫ i) ≫ π) := by rw [Category.assoc]; exact hf.projective
    have := geom_integral_of_closed ((f ≫ i) ≫ π)
    have snc : SNC ((f ≫ i) ≫ π) ((f ≫ i) ⁻¹' D) := by rw [Category.assoc]; exact hf.snc
    have := snc.smooth
    intro L H'
    have hb : Big H' := by
      dsimp only [H']
      rw [Scheme.Hom.comp_lineMap]
      exact (ha.pull_affine i).big.pull_birat hf.birat
    have hq : QEff (L ^ n / H' ^ (1 : ℕ)) := by
      rw [pow_one]
      rw [← he.eq_badUnion] at hne
      exact slope (f ≫ i) snc hb (fun e => hne (f.surjective.preimage_injective e))
    have hg := goodThreshold ((f ≫ i) ≫ π) hb hn hq
    exact ⟨by simpa using le_threshold ((f ≫ i) ≫ π) hg hn hq, hg⟩
  have bd : (1 : ℝ)/n ∈ lowerBounds (thresholds π D H) := by
    rintro _ ⟨_, _, _, i, _, hne, _, f, hf, rfl⟩
    exact (good i hne f hf).1
  have glb := isGLB_csInf ne ⟨_, bd⟩
  refine ⟨lt_of_lt_of_le (by positivity) (glb.2 bd), glb, ?_⟩
  intro Y _ _ i _ hne V f hf
  exact ⟨glb.1 ⟨Y, inferInstance, inferInstance, i, inferInstance, hne, V, f, hf, rfl⟩,
    (good i hne f hf).2⟩

end Numerical

public theorem positiveGeometricThreshold (he : ExceptionalLocusTheorem) : PositiveGeometricThreshold := by
  intro k _ _ X _ π _ _ D hD hne h H ha
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have := (geomProj π).surjective.nontrivial
  have hd := hD.preimage (geomProj π).continuous
  have hne' : geomProj π ⁻¹' D ≠ Set.univ :=
    fun e => hne ((geomProj π).surjective.preimage_injective (e.trans Set.preimage_univ.symm))
  have facts := he (geomπ π) hd hne'
  have : IsAffineHom (geomProj π) := isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback π (geomBase k)).flip inferInstance
  exact Numerical.goodTau (facts.props (facts.geom_iff.mpr h)) h (ha.pull_affine _)

end OAI.NumberTheory.Vojta.Geometry
