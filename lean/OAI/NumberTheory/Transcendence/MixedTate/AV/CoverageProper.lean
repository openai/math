module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGroupObj
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProjective
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import Mathlib.AlgebraicGeometry.Group.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Abelian varieties over fields

`AGp.AbVar` agrees with proper geometrically integral group scheme.
See `abVar_iff_of_field` and `covered`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [Field k] (G : AGp (Sp k))

theorem good_iff_of_field : G.Good ↔ GeometricallyIntegral G.alg.π := by
  let : GrpObj (Over.mk G.alg.π) := G.overGrp
  refine ⟨Good.geomIntegral, fun h => ⟨smooth_of_grpObj _, ⟨?_⟩⟩⟩
  intro K _ s Z i p hp
  have : IsIntegral Z := h.1 _ _ _ hp
  infer_instance

theorem abVar_iff_of_field :
    G.AbVar ↔ IsProper G.alg.π ∧ GeometricallyIntegral G.alg.π := by
  refine ⟨fun h => ⟨h.proper, h.toGood.geomIntegral⟩, ?_⟩
  rintro ⟨_,h⟩
  have hg := G.good_iff_of_field.mpr h
  have := hg.smooth
  have := GeometricallyIntegral.isIntegral_of_subsingleton G.alg.π
  refine ⟨hg, Coverage.projective_of_factorial G fun x => ?_⟩
  have := G.alg.π.isRegularLocalRing x
  exact IsRegularLocalRing.uniqueFactorizationMonoid _

/-- Every proper geom. integral group over k comes within scope,
including commutativity. -/
theorem covered (X : Over (Sp k)) [grp : GrpObj X]
    [IsProper X.hom] [GeometricallyIntegral X.hom] :
    ∃ G : AGp (Sp k), G.AbVar ∧ ∃ e : G.over = X, (e ▸ G.overGrp : GrpObj X) = grp := by
  have := isCommMonObj_of_isProper_of_geometricallyIntegral X
  have := isSFT_of_over_field X
  exact ⟨fromCommOver X, (abVar_iff_of_field _).mpr
    (show IsProper X.hom ∧ GeometricallyIntegral X.hom from ⟨inferInstance, inferInstance⟩),
    rfl, overGrp_fromCommOver X⟩

end OAI.NumberTheory.Transcendence.AGp
