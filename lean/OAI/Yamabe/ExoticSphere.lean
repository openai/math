module

public import OAI.Yamabe.Surgery.FillingCalibration
public import OAI.Yamabe.FourSphere
public import OAI.Yamabe.Manifolds.AtlasMathlib
public import OAI.Yamabe.Surgery.FillingMarking
public import OAI.Yamabe.CountTransfer.Calibration
import OAI.Yamabe.Localization.CountTransfer
import OAI.Yamabe.RoundSphere.Diffeomorphism

public section

open scoped Manifold

namespace OAI.Yamabe

open Surgery Manifolds

/-- Use the standard linear identification of the model space with Euclidean four-space. -/
noncomputable instance : ChartedSpace Coord4 filling :=
  charted filling (Rn.vec 4).toContinuousLinearEquiv

/-- The Mathlib atlas induces the smooth structure used in the count. -/
instance : CompatibleCharts (𝓡 4) filling :=
  charted_match filling (Rn.vec 4).toContinuousLinearEquiv

/-- The prescribed surgery realizes an exotic four-sphere with calibrated absolute degree two. -/
theorem filling_has_degree_two_and_is_exotic :
    Nonempty (DoubleFilling filling) ∧
      CountTransfer.Calibrated filling ∧ ExoticFourSphere filling := by
  have topo := filling_homeomorphic
  have degree := CountTransfer.calibrated_of_transfer filling topo
    (Localization.count_transfer_hypotheses filling_calibration)
  refine ⟨doubleFilling_of_surgery, degree,
    charted_isManifold filling (Rn.vec 4).toContinuousLinearEquiv, topo, ?_⟩
  rintro ⟨φ⟩
  exact degree.not_diffeomorphic_sphere (RoundSphere.diffeomorphicSphere_of_diffeomorphism φ)

/-- There is a smooth four-manifold homeomorphic but not diffeomorphic to the standard sphere. -/
theorem exotic_four_sphere_exists : ExoticFourSphereExists :=
  ⟨filling, inferInstance, inferInstance, filling_has_degree_two_and_is_exotic.2.2⟩

end OAI.Yamabe
