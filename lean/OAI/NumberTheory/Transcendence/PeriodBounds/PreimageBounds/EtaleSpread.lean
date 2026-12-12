module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericEtale
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import Mathlib.RingTheory.Algebraic.Integral
import all OAI.NumberTheory.Transcendence.Geo.RET.Spread

-- Reuse private field case and pullback helpers (short but save duplication)


namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Spread CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

set_option backward.isDefEq.respectTransparency false in
attribute [local instance] FractionRing.liftAlgebra in
public theorem GenericEtale.of_prerequisites : GenericEtale where
  exists_finite_etale A B _ _ _ _ _ _ _ _ _ _ := by
    let X := SFT.aff A B
    have := X.sft
    have fp : IsFP X.π := .mk
    let K := FractionRing A
    let L := FractionRing B
    have hp : IsPullback (Sp.map (algebraMap B L)) (Sp.map (algebraMap K L))
        X.π (Sp.map (algebraMap A K)) :=
      isPullback_SpecMap_of_isPushout _ _ _ _
        (CommRingCat.isPushout_iff_isPushout.mpr (inferInstanceAs (Algebra.IsPushout A B K L)))
    have : Algebra.FiniteType K L := RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
        (MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hp inferInstance))
    obtain ⟨hf, he⟩ := field_finite_etale K L
    obtain ⟨d, hd, h₁, h₂⟩ := shrink_finite_etale A⁰ K X fp
      ((transport_pb @IsFinite X _ hp).mpr hf)
      ((transport_pb @Etale X _ hp).mpr he)
    have hq := (Sp.pb_tensor A (Localization.Away d) B).flip
    exact ⟨d, nonZeroDivisors.ne_zero hd,
      RingHom.finite_algebraMap.mp
        ((IsFinite.SpecMap_iff _).mp ((transport_pb @IsFinite X _ hq).mp h₁)),
      RingHom.etale_algebraMap.mp
        ((HasRingHomProperty.Spec_iff (P := @Etale)).mp ((transport_pb @Etale X _ hq).mp h₂))⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
