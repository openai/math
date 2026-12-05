module
public import OAI.Yamabe.TorusCap.BoundaryHolonomyConnection
public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Tube.Gluing
import OAI.Yamabe.TorusCap.BoundaryHolonomyPullback
import OAI.Yamabe.Manifolds.Tube.Domains
import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

/-! # Seam and slice restriction -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.TorusCap
open BoundaryHolonomy
open Manifolds Monopole Boundary.Collar
open scoped Yamabe.NormedInstances

venues X E

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem sliceConnection_trX0 (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    (z : Configuration X) (y : Tor3) (v : Fin 3 → ℝ) :
    sliceConnection (configurationPointwiseTrace t B z) y v = (cutConfig t B z).A (0,y) (0,v) := by
  have e : sliceConnection (configurationPointwiseTrace t B z) y =
      (cutConfig t B z).A (0,y) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ) := by
    apply Hexagonal.clm_ext
    intro i
    rw [sliceConnection_e]
    exact pack_a (cutConfig t B z (0,y)) i
  rw [e]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem slice_seam {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup}
    (ht : t.Regular) (hB : B.Compatible t) (z : Configuration X) :
    Configuration.pair (sliceConnection (configurationPointwiseTrace t B z)) (fun y => (configurationPointwiseTrace t B z y).spinor)
      = (B.bundle.pull t.centralSlice).act 1 (fun y => (B.frame (0,y))⁻¹) (Configuration.pull t.centralSlice z) := by
  let f : Tor3 → Cyl := fun y => (0,y)
  refine Eq.trans (b := Configuration.pull f (cutConfig t B z)) ?_
    (pull_cut (f := f) ht hB (smooth_const.prodMk smooth_id) (fun _ _ => t.centralSlice_domain _) z)
  funext y
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro v
    change sliceConnection (configurationPointwiseTrace t B z) y v =
      (cutConfig t B z).A (0,y) (Manifolds.diff f y v)
    have df : Manifolds.diff f y v = (0,v) := by
      have e := diff_prodMk (x := y) (smoothAt_const (y := (0 : ℝ))) smoothAt_id
      rw [diff_const, diff_id] at e
      exact DFunLike.congr_fun e v
    rw [df, sliceConnection_trX0]
  · exact pack_v (cutConfig t B z (0,y))

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem sliceConnection_seam {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup}
    (ht : t.Regular) (hB : B.Compatible t) (z : Configuration X) :
    sliceConnection (configurationPointwiseTrace t B z)
      = ((B.bundle.pull t.centralSlice).act 1 (fun y => (B.frame (0,y))⁻¹) (Configuration.pull t.centralSlice z)).A := by
  exact congrArg Configuration.A (slice_seam ht hB z)

end Yamabe.TorusCap

end
end OAI
