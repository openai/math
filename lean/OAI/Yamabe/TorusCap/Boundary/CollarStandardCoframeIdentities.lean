module
public import OAI.Yamabe.TorusCap.Boundary.CollarStandardCoframeBasic
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.Monopole.OrdinaryEquation
import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Monopole.OrdinaryNaturality
import OAI.Yamabe.Monopole.EquationPullback
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Riemannian.Regularity

namespace OAI

/-! Collar normalization from solder normalization. -/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Yamabe.Manifolds Yamabe.Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
include E

variable {t : Tube X Tor3} {S : FramedBundle X Tor3 SO4}
variable {θ : Solder X E4} {q : Equation X}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem StandardEquation.solder (h : StandardEquation t S q) : StandardCoframe t S q.solderForm := by
  intro z hz
  exact ContinuousLinearMap.ext (h.theta z hz)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem StandardEquation.pos (h : StandardEquation t S q) (ht : t.Regular) :
    t.Oriented q.solderForm.orient threeTorusOrientation := by
  exact (StandardEquation.solder h).pos ht

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem StandardEquation.metric (h : StandardEquation t S q) :
    Set.EqOn (Riemannian.pullWithin t.embedding t.domain q.metric) (Solder.metric Hexagonal.frame) t.domain := by
  exact (StandardEquation.solder h).metric

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
/-- To verify the standard collar equation, it's sufficient to check it for the solder and to
check that the equation is ordinary on the tube. -/
theorem StandardCoframe.standardOnCollar (h : StandardCoframe t S q.solderForm) (ht : t.Regular)
    (hS : S.Compatible t)
    (hq : q.RegularBackground S.bundle)
    (ha : q.AgreesOn (Equation.ordinary S.bundle q.solderForm) (t.embedding '' t.domain)) : StandardEquation t S q := by
  have ud := t.uniqueDiffOnLeaves_domain
  have m := Set.mapsTo_univ t.embedding t.domain
  have hi := fun z (hx : z ∈ t.domain) => ht.invertible hx
  have p := hS.regular_bundle.regularOn (s := Set.univ)
  have e := (ha.pullW (Set.mapsTo_image ..)).trans (Equation.pullW_ordinaryW
    ud uniqueDiffOnLeaves_univ (ht.smoothOn.of_le le_top) m hi (p.of_le le_top)
    (fun _ hx => (hq.solder _ hx).of_le le_top))
  have pull := hq.pullW ud uniqueDiffOnLeaves_univ ht.smoothOn m hi p
  unfold StandardEquation cutQ
  refine e.frameW.trans ?_
  refine (Equation.frameW_ordinaryW ud ((p.pull ht.smoothOn m).of_le le_top) Bundle.regularOn_one
    (hS.smooth_frame.smoothBundleMapOn.inv.of_le le_top)
    (fun _ hx => (pull.solder _ hx).of_le le_top)).trans ?_
  have et : Set.EqOn ((q.solderForm.pullWithin t.embedding t.domain).rotate S.frame⁻¹) Hexagonal.frame t.domain := by
    intro z hz
    refine ContinuousLinearMap.ext fun v => ?_
    rw [Solder.rotate, Solder.pullWithin, h z hz,
      ContinuousLinearMap.comp_apply, Pi.inv_apply, map_inv]
    exact (OrthogonalAction.rot SO4 E4 _).symm_apply_apply _
  rw [cylinderEquation_eq]
  exact (Equation.ordinaryW_congr et).trans (Equation.ordinaryW_mono Bundle.regularOn_one
    good_cylinderEquation.solder (Set.subset_univ _) ud uniqueDiffOnLeaves_univ)

end Yamabe.TorusCap.Boundary.Collar

end
end
end OAI
