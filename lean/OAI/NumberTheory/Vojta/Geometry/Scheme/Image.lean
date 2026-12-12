module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import OAI.NumberTheory.Transcendence.Geo.Point.Density

/-!
# Scheme-theoretic images
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem irreducibleSpace_of_isDominant [IrreducibleSpace X] [IsDominant f] :
    IrreducibleSpace Y := by
  rw [irreducibleSpace_def, Set.top_eq_univ, ← f.denseRange.closure_eq, ← Set.image_univ]
  exact (((irreducibleSpace_def X).mp inferInstance).image _ f.continuous.continuousOn).closure

theorem isIntegral_of_schemeDominant [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    [IsIntegral X] : IsIntegral Y := by
  have := IsSchemeTheoreticallyDominant.isReduced f
  have := irreducibleSpace_of_isDominant f
  exact isIntegral_of_irreducibleSpace_of_isReduced _

open CategoryTheory.Limits in
theorem geomIntegral_of_schemeDominant {Z : Scheme.{u}} (g : Y ⟶ Z)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] [IsIntegral Z] [Subsingleton Z]
    (h : GeometricallyIntegral (f ≫ g)) : GeometricallyIntegral g := by
  constructor
  intro K _ z P fst snd hp
  have : Flat fst := MorphismProperty.of_isPullback hp.flip inferInstance
  have := h.geometrically_isIntegral _ _ _ ((IsPullback.of_hasPullback f _).paste_vert hp)
  exact isIntegral_of_schemeDominant (pullback.snd f fst)

theorem isIntegral_image [QuasiCompact f] [IsIntegral X] : IsIntegral f.image :=
  isIntegral_of_schemeDominant f.toImage

theorem isOpenImmersion_of_isSchemeTheoreticallyDominant
    [QuasiCompact f] [IsImmersion f] [IsSchemeTheoreticallyDominant f] : IsOpenImmersion f := by
  have : IsSchemeTheoreticallyDominant (f.toImage ≫ f.imageι) := by simpa
  have := IsSchemeTheoreticallyDominant.of_comp f.toImage f.imageι
  have := IsSchemeTheoreticallyDominant.isIso f.imageι
  rw [← f.toImage_imageι]
  infer_instance

theorem isOpenImmersion_of_isDominant [QuasiCompact f] [IsImmersion f]
    [IsDominant f] [IsReduced Y] : IsOpenImmersion f :=
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  isOpenImmersion_of_isSchemeTheoreticallyDominant f

end OAI.NumberTheory.Vojta.Geometry
