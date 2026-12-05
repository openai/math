module

public import OAI.Yamabe.Monopole.SpinorLaplacianDef
public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import OAI.Yamabe.TorusCap.Flux.BoundaryIntegrals
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Manifolds.Tube.CollarOrientation
public import OAI.Yamabe.Manifolds.Tube.Covers
public import OAI.Yamabe.Manifolds.TorusOrientation
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.LaplacianOrthogonal
import OAI.Yamabe.Dirac.SymbolAlgebra
import OAI.Yamabe.TorusCap.Boundary.CollarCut
import OAI.Yamabe.TorusCap.TangentialDerivative
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.TorusCap.Boundary.CollarStandardCoframeIdentities
import OAI.Yamabe.TorusCap.BoundaryFieldSliceCalculus
import OAI.Yamabe.Monopole.ChiralActionLie
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Manifolds.Bundle.SpinorNorm
import OAI.Yamabe.Localization.TorusDivergence

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Seam.ChernWeil.ChargeEstimates

open scoped Yamabe.NormedInstances RealInnerProductSpace
open Manifolds TorusCap
open Monopole TorusCap.Boundary.Collar Set MeasureTheory

-- disambiguate Localization.Seam

section Hex
variable {c : Configuration (ℝ × Tor3)} {S : Set (ℝ × Tor3)}

private theorem nabla (p : ℝ × Tor3) (w) :
    cylinderEquation.nablaW 1 c.A c.v S p w =
      diffWithin c.v S p w + Spinor.act (c.A p w) (c.v p) := by
  unfold Equation.nablaW Bundle.positiveSpinors
  rw [Bundle.push_one, Bundle.one_covariantDerivativeWithin, ← SpinGaugeGroup.dLie_pos_gauge]
  rfl

-- In the seam Dirac operator, the tangential covariant derivatives
-- are the tangential components of the bulk nabla.
private theorem tangential {u : TangentialTrace} (hu : Smooth 1 u)
    (hm : MapsTo (Prod.mk 0) univ S)
    (y : Tor3) (hv : SmoothWithin 1 c.v S (0, y))
    (he : ∀ y, u y = (pack (c (0, y))).tan) (i : Fin 3) :
    cylinderEquation.nablaW 1 c.A c.v S (0, y) (0, Hexagonal.e i) =
      (sliceDerivative i u y + TangentialFiber.adjoint ((u y).connection i) (u y)).spinor := by
  have he' : (fun y => TangentialFiber.vL (u y)) = c.v ∘ Prod.mk 0 := by
    funext z
    rw [TangentialFiber.vL_apply, he, pack_v]
    rfl
  have hd : sliceDerivative i (c.v ∘ Prod.mk 0) y = (sliceDerivative i u y).spinor := by
    rw [← he', sliceDerivative_clm hu, TangentialFiber.vL_apply]
  unfold sliceDerivative diff at hd
  rw [diffWithin_comp (mem_univ y) uniqueDiffOnLeaves_univ hv (smoothWithin_const.prodMk smoothWithin_id) hm,
    diffWithin_inr (mem_univ y) uniqueDiffOnLeaves_univ] at hd
  rw [nabla, TangentialFiber.v_add, TangentialFiber.v_adjoint, he y, pack_a, pack_v]
  exact congrArg (· + Spinor.act (c.A (0,y) (0, Hexagonal.e i)) (c.v (0,y))) hd

private theorem dirac {u : TangentialTrace} (hu : Smooth 1 u) (hm : MapsTo (Prod.mk 0) univ S)
    (y : Tor3) (hv : SmoothWithin 1 c.v S (0, y)) (he : ∀ y, u y = (pack (c (0, y))).tan) :
    cylinderEquation.diracWithin 1 c.A c.v S (0, y) =
      cylinderEquation.nablaW 1 c.A c.v S (0, y) (1,0) + Flux.dirac u y := by
  change Dirac.contract Spinor.cliff (Hexagonal.frame (0, y)) (cylinderEquation.nablaW 1 c.A c.v S (0, y)) = _
  have hcol i : (Hexagonal.frame (0, y)).inverse (E4.basis i) = Hexagonal.col i := by
    rw [Hexagonal.frame_inverse, ← Hexagonal.frameL_col]
    exact ContinuousLinearEquiv.symm_apply_apply ..
  rw [Dirac.contract_apply_sum E4.basis, Fin.sum_univ_succ]
  simp only [Spinor.cliff_zero, hcol, Hexagonal.col_zero, Hexagonal.col_succ,
    Flux.dirac, TangentialFiber.v_sum, TangentialFiber.v_sym, tangential hu hm y hv he]

end Hex

venues X E
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {z : Configuration X} {u : TangentialTrace}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem norm_v (p : ℝ × Tor3) :
    ‖(cutConfig t B z).v p‖ = ‖z.v (t p)‖ :=
  SpinGaugeGroup.norm_pos _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem v (he : ⇑u = configurationPointwiseTrace t B z) (y : Tor3) :
    (u y).spinor = (cutConfig t B z).v (0, y) := by
  rw [he, configurationPointwiseTrace, configurationLocal, Function.comp_apply, pack_v]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem edge (hc : t.Covers) (he : ⇑u = configurationPointwiseTrace t B z)
    (h : ∀ y, ‖(u y).spinor‖ ≤ 1)
    (x : X) (hx : ¬ Inside x) : ‖z.v x‖ ≤ 1 := by
  obtain ⟨y, rfl⟩ := (hc x).resolve_left hx
  have hy := h y
  rw [v he, norm_v] at hy
  exact hy

variable {q : Equation X} (hr : CollarCompatible t B q) (hz : B.bundle.SmoothConfig ⊤ z) (hop : q.operator B.bundle z = 0)
  (he : ⇑u = configurationPointwiseTrace t B z)
include hr hz hop he

-- Normal derivative of squared norm, using Dirac to exchange normal
-- derivative for tangential Dirac.
omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
private theorem normal (y : Tor3) :
    diffWithin ((fun x => ‖z.v x‖ ^ 2) ∘ t) t.domain (0, y) (1, 0) =
      -2 * ⟪Flux.dirac u y, (u y).spinor⟫ := by
  let c := cutConfig t B z
  have hz1 : B.bundle.SmoothConfig 1 z := fun x => (hz x).of_le le_top
  have hc := xo_cutConfig hr.tube hr.bundle hz1 _ (t.centralSlice_domain y)
  have hm : MapsTo (Prod.mk 0) univ t.domain := fun z _ => t.centralSlice_domain z
  have hu := u.smooth
  have hv : SmoothWithin 1 c.v t.domain (0, y) := by
    simpa only [Bundle.positiveSpinors, Bundle.push_one, Bundle.smoothSectionWithin_one] using hc.v
  have hd : cylinderEquation.diracWithin 1 c.A c.v t.domain (0, y) = 0 :=
    ((Equation.operatorWithin_eq_zero ..).mp (hr.operatorWithin_cutConfig_zero hz1 hop (t.centralSlice_domain y))).2
  rw [dirac hu hm y hv (congrFun he)] at hd
  calc
    _ = diffWithin (fun p => ‖c.v p‖ ^ 2) t.domain (0, y) (1, 0) := by
      simp only [c, Function.comp_def, norm_v]
    _ = 2 * ⟪cylinderEquation.nablaW 1 c.A c.v t.domain (0, y) (1, 0), c.v (0, y)⟫ := by
      rw [real_inner_comm]
      exact Bundle.diffWithin_norm_sq SpinGaugeGroup.inner_pos t.uniqueDiffOnLeaves_domain (t.centralSlice_domain y) Bundle.regularWithin_one _ hc.v _
    _ = _ := by
      rw [eq_neg_of_add_eq_zero_left hd, inner_neg_left, v he]
      ring

public theorem spin_identity [CompactSpace X] {o : Orientation X}
    (hc : t.Covers) (ho : o.Regular) (hp : t.Oriented o threeTorusOrientation) :
    (∫ x, q.heat z x ∂q.metric.volumeMeasure) = t.side.boundarySign * (-2 * Flux.spin u) := by
  have hg := hr.validEquation.metric (ok_rot hr.tube hr.bundle).regular_bundle
  have hf : Smooth 2 (fun x => ‖z.v x‖ ^ 2) := fun x =>
    ((hz x).of_le le_top).norm_sq_v
  unfold Equation.heat Flux.spin
  rw [ChernWeil.integral_lap ho hr.tube hc hp hg hr.equation_on_collar.metric hf]
  simp only [normal hr hz hop he, integral_const_mul]

end Yamabe.Localization.Seam.ChernWeil.ChargeEstimates

end OAI
