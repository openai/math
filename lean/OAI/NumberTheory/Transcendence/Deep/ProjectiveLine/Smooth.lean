module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

/-! # Smoothness of projective space -/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

open PSpace in
set_option backward.isDefEq.respectTransparency.types false in
instance (S : Scheme.{0}) (ι : Type) [Finite ι] :
    Smooth (prod.fst : S ⨯ PSpace ι ⟶ S) := by
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth)
    (relChart S) (iSup_relChart S)
  intro i
  rw [← relChartIso_hom_over]
  infer_instance

instance (S : Scheme.{0}) : Smooth (ProjectiveLine.π S) := by
  unfold ProjectiveLine.π
  infer_instance

end AlgebraicGeometry
