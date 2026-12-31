module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Tour
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourAssemble
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.Digit.ShellClosure
import OAI.AlgebraicGeometry.Langlands.Berk.CurveClosure

/-!
# Pricing the tours: closure
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open AlgebraicGeometry.Langlands

theorem tourAPI : TourAPI := by
  exact @via_shared haveKinematics' haveBridge Digit.shellAPI Berk.curvesAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
