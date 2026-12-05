module

public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import OAI.Yamabe.TorusCap.Flux.BoundaryIntegrals
public import OAI.Yamabe.Clutching.FillingCharge
public import OAI.Yamabe.Manifolds.TorusOrientation
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.TorusCap.Flux.ChernSimons
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.TorusOrientationLaws
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.TorusCap.TangentialDerivative

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Seam.ChernWeil.ChargeEstimates

open scoped Yamabe.NormedInstances
open Manifolds TorusCap

open Monopole TorusCap.Boundary.Collar Clutching Set

venues X E
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem pot (z : Configuration X) :
    (cutConfig t B z).A =
      (B.bundle.adjointGaugeBundle.pull t.embedding).potentialWithin (SpinGaugeGroup.adj ∘ B.frame)
        (Connection.pullWithin t.embedding t.domain z.A) t.domain := by
  change (B.bundle.adjointGaugeBundle.pull t.embedding).gaugeWithin (1 : Bundle (ℝ × Tor3) SpinGaugeGroup).adjointGaugeBundle (SpinGaugeGroup.adj ∘ B.frame⁻¹) _ _ = _
  rw [Bundle.adjointGaugeBundle_one, show SpinGaugeGroup.adj ∘ B.frame⁻¹ = (SpinGaugeGroup.adj ∘ B.frame)⁻¹ from
    funext fun x => map_inv SpinGaugeGroup.adj _]
  rfl

-- Passing to seam commutes with taking a potential.
omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
private theorem seam (ht : t.Regular) (hB : B.Compatible t)
    (z : Configuration X) (y : Tor3) (i : Fin 3) :
    MarkedFillings.seamConn t B z.A y (Hexagonal.e i) = (configurationPointwiseTrace t B z y).connection i := by
  let f := Prod.mk (0:ℝ) (β := Tor3)
  let g := SpinGaugeGroup.adj ∘ B.frame
  let P := B.bundle.adjointGaugeBundle.pull t.embedding
  let A := Connection.pullWithin t.embedding t.domain z.A
  have hf : MapsTo f univ t.domain := fun x _ => t.centralSlice_domain x
  have hg : P.SmoothFrameWithin 1 g t.domain (f y) :=
    ((hB.smooth_frame _ (t.centralSlice_domain y)).of_le le_top).push SpinGaugeGroup.adj
  have hpull : Connection.pull t.centralSlice z.A = Connection.pullWithin f univ A := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    change z.A _ (diff t.centralSlice x v) =
      z.A _ (diffWithin t t.domain (0, x) (diffWithin (Prod.mk (0:ℝ)) univ x v))
    rw [ht.diff_centralSlice, diffWithin_inr (mem_univ _) uniqueDiffOnLeaves_univ]
    rfl
  rw [configurationPointwiseTrace, configurationLocal, Function.comp_apply, pack_a]
  change (P.pull f).potentialWithin (g ∘ f) (Connection.pull t.centralSlice z.A) univ y (Hexagonal.e i) =
    (cutConfig t B z).A (0, y) (0, Hexagonal.e i)
  rw [pot, hpull, Bundle.potentialWithin_pullWithin (f := f) (mem_univ y) uniqueDiffOnLeaves_univ t.uniqueDiffOnLeaves_domain
    (smoothWithin_const.prodMk smoothWithin_id) hf hg]
  dsimp only [f, Connection.pullWithin, ContinuousLinearMap.comp_apply]
  rw [diffWithin_inr (mem_univ _) uniqueDiffOnLeaves_univ]
  rfl

public theorem charge_identity [CompactSpace X] {o : Orientation X}
    (ht : t.Regular) (hc : t.Covers) (hB : B.Compatible t)
    (ho : o.Regular) (hp : t.Oriented o threeTorusOrientation)
    {z : Configuration X} (hz : B.bundle.SmoothConfig ⊤ z) {u : TangentialTrace} (he : ⇑u = configurationPointwiseTrace t B z) (i : Node) :
    o.integralForm univ (chernWeil B.bundle.adjointGaugeBundle z.A i) +
      8 * Real.pi ^ 2 * MarkedFillings.relativeCharge t o threeTorusOrientation B i =
        t.side.boundarySign * Flux.charge u i := by
  have hd : Module.finrank ℝ E = 4 := by
    rw [← (LinearEquiv.ofBijective _ (hp _ (t.centralSlice_domain 0)).1).finrank_eq]
    simp [Module.finrank_prod]
  have h := MarkedFillings.relativeCharge_formula hd (by simp) ht hc ho regular_threeTorusOrientation hp hB
    (hz.A.of_le le_top) i
  rw [Flux.int_cs_eq_charge u u.smooth _ (by rw [he]; exact seam ht hB z)] at h
  linarith only [h]

end Yamabe.Localization.Seam.ChernWeil.ChargeEstimates

end OAI
