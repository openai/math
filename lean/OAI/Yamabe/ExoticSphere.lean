module

public import OAI.Yamabe.Surgery.FillingCalibration
public import OAI.Yamabe.FourSphere
public import OAI.Yamabe.Manifolds.AtlasMathlib
public import OAI.Yamabe.Surgery.FillingMarking
public import OAI.Yamabe.CountTransfer.Calibration
import OAI.Yamabe.Localization.CountTransfer
import OAI.Yamabe.RoundSphere.Diffeomorphism
import Mathlib.Analysis.Normed.Module.Connected

public section

open scoped Manifold ContDiff

namespace OAI.Yamabe

open Surgery Manifolds

variable (j : ℕ)

instance : CompactSpace (filling j) :=
  inferInstanceAs (CompactSpace (ExceptionalCap.filledManifold j))

instance : ConnectedSpace (filling j) := by
  obtain ⟨e⟩ := filling_homeomorphic j
  exact e.connectedSpace_iff.mpr <|
    isConnected_iff_connectedSpace.mp (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)

/-- Mathlib atlas via the canonical vector identification. -/
noncomputable instance : ChartedSpace Coord4 (filling j) :=
  charted (filling j) (Rn.vec 4).toContinuousLinearEquiv

instance : IsManifold (𝓡 4) ∞ (filling j) :=
  charted_isManifold (filling j) (Rn.vec 4).toContinuousLinearEquiv

/-- The atlas agrees with the smooth structure in which we work. -/
instance : CompatibleCharts (𝓡 4) (filling j) :=
  charted_match (filling j) (Rn.vec 4).toContinuousLinearEquiv

/-- The prescribed double filling has calibrated absolute degree
`2 * ((2 * j + 1) * (4 * j + 1)) ^ 2` and is an exotic four-sphere. -/
theorem filling_is_calibrated_and_exotic :
    Nonempty (DoubleFilling j (filling j)) ∧
      CountTransfer.Calibrated j (filling j) ∧ ExoticFourSphere (filling j) := by
  have topo := filling_homeomorphic j
  have degree := CountTransfer.calibrated_of_transfer j _ topo
    (Localization.count_transfer_hypotheses (filling_calibration j))
  refine ⟨doubleFilling_of_surgery j, degree, inferInstance, topo, ?_⟩
  rintro ⟨φ⟩
  exact degree.not_diffeomorphic_sphere (RoundSphere.diffeomorphicSphere_of_diffeomorphism φ)

/-- At index zero the filling is X(3,4,0) and the calibrated absolute degree is two. -/
theorem filling_has_degree_two_and_is_exotic :
    Nonempty (DoubleFilling 0 (filling 0)) ∧
      CountTransfer.Calibrated 0 (filling 0) ∧ ExoticFourSphere (filling 0) :=
  filling_is_calibrated_and_exotic 0

/-- There is a smooth four-manifold homeomorphic but not diffeomorphic to the standard sphere. -/
theorem exotic_four_sphere_exists : ExoticFourSphereExists :=
  ⟨filling 0, inferInstance, inferInstance, filling_has_degree_two_and_is_exotic.2.2⟩

end OAI.Yamabe
