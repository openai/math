module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Smooth
public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileDegree
import OAI.NumberTheory.Langlands.OrbitsPlaceLabel

/-!
# Identification of the degree parameter
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Tower
open _root_.MeasureTheory FundamentalCurve FundamentalCurve.Tower
open scoped CompactlySupported

variable {B : Base} [B.Valid] [HaveStabilizers] (T : Tower B) [T.Valid]
  [SecondCountableTopology T.K] [(Level.full : T.Level).CompactLaws]

public lemma degree : deg T.K = (Level.full : T.Level).divDegC := by
  apply LinearMap.ext
  intro u
  have h : Integrable u (placeMeasure T.K) :=
    u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport
  change (∫ x, u x ∂Measure.sum (placeProb T.K)) = _
  rw [integral_sum_measure h]
  calc
    _ = ∑' p, ∫ x, u x ∂((Level.full : T.Level).compactLaw (Place.ratEquiv p)) :=
      tsum_congr fun p => congrArg (fun μ => ∫ x, u x ∂μ) (T.placeProb_eq_compactLaw p)
    _ = _ := (Place.ratEquiv.tsum_eq
      (fun v => ∫ x, u x ∂((Level.full : T.Level).compactLaw v))).trans
        ((Level.full : T.Level).divDegC_def u).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Tower
