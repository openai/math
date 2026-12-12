module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import OAI.NumberTheory.Transcendence.Geo.Deligne.Ratio
import OAI.NumberTheory.Transcendence.Geo.Blowup.Proper
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # Geometric inputs to valuation lemmas -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

theorem Deligne.RatioBlowup.assemblyStep : Deligne.RatioBlowup :=
  Deligne.RatioBlowup.of_proper (fun _ _ h hp => hp.proper h)

theorem SnPair.ProjectiveInputs.assemblyStep : SnPair.ProjectiveInputs where
  smooth X := Smooth.isReduced X.π
  prod X Y := by
    intro _ _
    rw [← (SFT.fst X Y).over]
    have : IsProjective (SFT.fst X Y).hom :=
      CategoryTheory.MorphismProperty.of_isPullback (SFT.prod_pb X Y).flip inferInstance
    infer_instance
  affine X := IsQuasiProjective.of_affine X.π

end OAI.NumberTheory.Transcendence
