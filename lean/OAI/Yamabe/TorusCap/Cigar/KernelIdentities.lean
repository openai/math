module
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Boundary
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.TorusCap.Boundary.CollarTraceDefinitions
public import OAI.Yamabe.TorusCap.TraceDecomposition
public import OAI.Yamabe.TorusCap.DiskBundle.Tube
public import OAI.Yamabe.TorusCap.DiskBundle.SpinCollar
public import OAI.Yamabe.TorusCap.DiskBundle.SpinEquation
public import OAI.Yamabe.TorusCap.DiskBundle.SpinReference
public import OAI.Yamabe.Gauge.SobolevOperator
public import OAI.Yamabe.Gauge.SobolevOrder
public import OAI.Analysis.Fredholm.Index
import OAI.Yamabe.TorusCap.Cigar.KernelAlgebra
import OAI.Yamabe.TorusCap.Bochner.Kernel
import OAI.Yamabe.TorusCap.DiskBundle.Space
import OAI.Yamabe.TorusCap.Boundary.CollarTraceMaps
import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
import OAI.Yamabe.TorusCap.FourierCigar
import OAI.Yamabe.TorusCap.FullTrace.Block
import OAI.Yamabe.Dirac.Fredholm
import OAI.Yamabe.TorusCap.DiskBundle.SpinSolution
import OAI.Yamabe.Gauge.SobolevAugmentation
import OAI.Yamabe.Boundary.TransmissionIndex
import OAI.Yamabe.Manifolds.Bundle.SobolevSections
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Tube.Boundary
import OAI.Yamabe.TorusCap.Cigar.TransmissionRank
import OAI.Yamabe.Monopole.TorusMatter

namespace OAI

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

/-!
# Linear transmission on a cap sector

Implementation of `sector_bvp`.

## The incoming full polarisation

For each axial parameter, choose full positive projection including transverse soft
modes. Its complement takes the remaining soft modes. Tangential trace maps each onto
the corresponding physical incoming space, up to soft; for the positive projection the
map is exactly bijective onto cigar incoming traces.
-/

noncomputable section
namespace Yamabe.TorusCap.Cigar.Kernel.BoundaryKernel
open FullTrace MeasureTheory Sobolev Manifolds Monopole
open scoped RealInnerProductSpace

variable (t : TorusAngles)

/-- Positive, including soft Z. -/
private def incomingProjector : FullTrace →L[ℝ] FullTrace := plus t + lowModeZ t

/-- Complement. -/
private def complementProjector : FullTrace →L[ℝ] FullTrace := minus t + (lowMode t - lowModeZ t)

private theorem lowModeZ_zero {u : FullTrace} (h : lowMode t u = 0) : lowModeZ t u = 0 := by
  rw [← lowModeZ_lowMode, h, map_zero]

private theorem P_plus (u : FullTrace) : incomingProjector t (plus t u) = plus t u := by
  unfold incomingProjector
  rw [add_apply, plus_plus, lowModeZ_zero t (lowMode_plus ..), add_zero]

private theorem P_lowModeZ (u : FullTrace) : incomingProjector t (lowModeZ t u) = lowModeZ t u := by
  unfold incomingProjector
  rw [add_apply, lowModeZ_lowModeZ]
  nth_rw 1 [← lowMode_lowModeZ]
  rw [plus_lowMode, zero_add]

private theorem complementProjector_minus (u : FullTrace) : complementProjector t
    (minus t u) = minus t u := by
  unfold complementProjector
  rw [add_apply, sub_apply, minus_minus,
    lowMode_minus, lowModeZ_zero t (lowMode_minus ..), sub_zero, add_zero]

private theorem comps : ProjectionIdentities (incomingProjector t) (complementProjector t) where
  total u := calc
    _ = plus t u + minus t u + lowMode t u := by
      change (plus t u + lowModeZ t u) + (minus t u + (lowMode t u - lowModeZ t u)) = _
      abel
    _ = u := FullTrace.plus_minus_lowMode t u
  pp u := by
    change incomingProjector t (plus t u + lowModeZ t u) = plus t u + lowModeZ t u
    rw [map_add, P_plus, P_lowModeZ]

private theorem compact_lowMode : IsCompactOperator (lowMode t) :=
  ContinuousLinearMap.compact_of_finiteDimensional_range (FullTrace.finite_lowMode t)

private theorem polar :
    Polar (Boundary.bhat BoundaryFiber.sym (Gauge.gaugeOrder + 1)) (complementProjector t) (incomingProjector t) := by
  have cz : IsCompactOperator (lowModeZ t) := by
    have : lowModeZ t = lowMode t ∘L lowModeZ t :=
      ContinuousLinearMap.ext fun x => (lowMode_lowModeZ t x).symm
    rw [this]
    exact (compact_lowMode t).comp_clm (lowModeZ t)
  refine Polar.of_compact_change (minus t) (plus t) (comps t) ?_ ?_
    (FullTrace.isCompact_bhat_minus t) (FullTrace.isCompact_bhat_plus t)
  · rw [complementProjector, add_sub_cancel_left]
    exact (compact_lowMode t).sub cz
  · rwa [incomingProjector, add_sub_cancel_left]

private theorem orthogonal {x y : FullTrace} (hx : complementProjector t x = 0)
    (hy : incomingProjector t y = 0) :
    (∫ z, ⟪x.eval z, y.eval z⟫) = 0 := by
  have hi (u v : FullTrace) : Integrable (fun z => ⟪u.eval z, v.eval z⟫) :=
    integrable_torus ((u.continuous_eval TangentialTrace.ord).inner (v.continuous_eval TangentialTrace.ord))
  have hz : (0 : FullTrace).eval = 0 := by
    rw [← Modes.coe_toContinuous TangentialTrace.ord, map_zero]
    rfl
  have h : incomingProjector t x = x := by
    have h := (comps t).total x
    rwa [hx, add_zero] at h
  calc
    _ = ∫ z, ⟪(incomingProjector t x).eval z, y.eval z⟫ := by rw [h]
    _ = ∫ z, ⟪x.eval z, (incomingProjector t y).eval z⟫ := by
      simp only [incomingProjector, add_apply, Modes.eval_add TangentialTrace.ord, Pi.add_apply,
        inner_add_left, inner_add_right]
      rw [integral_add (hi ..) (hi ..), integral_add (hi ..) (hi ..),
        l2inner_plus, l2inner_lowModeZ]
    _ = 0 := by simp [hy, hz]

private theorem adj_bd {u : FullTrace} (h : complementProjector t u = 0) :
    plus t u + lowModeZ t u = u := by
  have h' := (comps t).total u
  rw [h, add_zero] at h'
  exact h'

/-! Lift incoming data. -/

private def leftLift : TangentialTrace →L[ℝ] FullTrace :=
  liftMinus t + FullTrace.ofTan ∘L TangentialTrace.ofX t ∘L TangentialTrace.axialProjection t

private def rightLift : TangentialTrace →L[ℝ] FullTrace :=
  liftPlus t + FullTrace.ofTan ∘L TangentialTrace.ofZ t ∘L TangentialTrace.transverseProjection t

private theorem lowModeZ_apply (u : FullTrace) :
    lowModeZ t u = FullTrace.ofTan (TangentialTrace.ofZ t (TangentialTrace.transverseProjection t (tan u))) := rfl

private theorem tan_leftLift (u : TangentialTrace) :
    tan (leftLift t u) = ChamberDegree.weakIncl t (ChamberDegree.weakLin t u) := by
  rw [leftLift, add_apply, ContinuousLinearMap.comp_apply, map_add,
    tan_liftMinus, tan_ofTan, ContinuousLinearMap.comp_apply]
  apply TangentialTrace.ext_split t <;> simp

private theorem tan_rightLift (u : TangentialTrace) :
    tan (rightLift t u) = incl t (proj t u) := by
  rw [rightLift, add_apply, ContinuousLinearMap.comp_apply, map_add,
    tan_liftPlus, tan_ofTan, ContinuousLinearMap.comp_apply]
  apply TangentialTrace.ext_split t <;> simp

private theorem complementProjector_leftLift (u : TangentialTrace) :
    complementProjector t (leftLift t u) = leftLift t u := by
  let x := FullTrace.ofTan (TangentialTrace.ofX t (TangentialTrace.axialProjection t u))
  have hx : lowMode t x = x := by
    unfold x
    rw [lowMode_ofTan, TangentialTrace.ofX_apply, TangentialTrace.projection_lowMode_lowModeIncl]
  have hm : minus t x = 0 := by rw [← hx, minus_lowMode]
  have hz : lowModeZ t x = 0 := by
    unfold x
    rw [lowModeZ_apply, tan_ofTan, TangentialTrace.transverseProjection_ofX, map_zero, map_zero]
  have hq : complementProjector t x = x := by
    change minus t x + (lowMode t x - lowModeZ t x) = x
    rw [hm, hz, hx, zero_add, sub_zero]
  change complementProjector t (liftMinus t u + x) = liftMinus t u + x
  rw [map_add, ← minus_liftMinus, complementProjector_minus, hq]

private theorem P_rightLift (u : TangentialTrace) :
    incomingProjector t (rightLift t u) = rightLift t u := by
  have eqn : rightLift t u = liftPlus t u + lowModeZ t (FullTrace.ofTan u) := by
    rw [lowModeZ_apply, tan_ofTan]
    rfl
  rw [eqn, map_add, ← plus_liftPlus, P_plus, P_lowModeZ]

private theorem leftLift_tan_minus (u : FullTrace) :
    leftLift t (tan (minus t u)) = minus t u := by
  have hx : TangentialTrace.axialProjection t (tan (minus t u)) = 0 := by
    have := TangentialTrace.axialProjection_projection t .low (tan (minus t u))
    rw [ite_eq_left rfl, ← tan_lowMode, lowMode_minus, map_zero, map_zero] at this
    exact this.symm
  rw [leftLift, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, liftMinus_tan_minus, hx, map_zero, map_zero, add_zero]

private theorem rightLift_tan_plus (u : FullTrace) :
    rightLift t (tan (plus t u)) = plus t u := by
  rw [rightLift, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  rw [liftPlus_tan_plus, ← lowModeZ_apply, lowModeZ_zero t (lowMode_plus ..), add_zero]

private theorem rightLift_tan_lowModeZ (u : FullTrace) :
    rightLift t (tan (lowModeZ t u)) = lowModeZ t u := by
  have h : liftPlus t (tan (lowModeZ t u)) = 0 := by
    let v := liftPlus t (tan (lowModeZ t u))
    have hz : tan v = 0 := by
      unfold v
      rw [tan_liftPlus, lowModeZ_apply, tan_ofTan]
      apply TangentialTrace.ext_split t <;> simp
    have hp : plus t v = v := plus_liftPlus t _
    have := liftPlus_tan_plus t v
    rw [hp, hz, map_zero] at this
    exact this.symm
  rw [rightLift, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  rw [h, ← lowModeZ_apply, lowModeZ_lowModeZ, zero_add]

/-- Lift cigar incoming data to full positive with Z. -/
private def iR : IncomingTrace t →L[ℝ] FullTrace := rightLift t ∘L incl t

private theorem P_iR (x : IncomingTrace t) : incomingProjector t (iR t x) = iR t x := P_rightLift t _

private theorem tan_iR (x : IncomingTrace t) : tan (iR t x) = incl t x := by
  rw [iR, ContinuousLinearMap.comp_apply, tan_rightLift, proj_incl]

private theorem row_iR (x : IncomingTrace t) : proj t (tan (iR t x)) = x := by
  rw [tan_iR, proj_incl]

private theorem iR_row_P (u : FullTrace) : iR t
    (proj t (tan (incomingProjector t u))) = incomingProjector t u := by
  have h : rightLift t (tan (incomingProjector t u)) = incomingProjector t u := by
    rw [incomingProjector, add_apply, map_add tan, map_add,
      rightLift_tan_plus, rightLift_tan_lowModeZ]
  rw [iR, ContinuousLinearMap.comp_apply, ← tan_rightLift, h, h]

private theorem incoming_test {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (r : TangentialTrace × TangentialTrace →L[ℝ] Z)
    (hr : (r ∘L (ChamberDegree.weakIncl t).prodMap (incl t)).IsFredholm) :
    ((r ∘L tan.prodMap tan) ∘L (complementProjector t).prod (incomingProjector t)).IsFredholm := by
  let iL := leftLift t ∘L ChamberDegree.weakIncl t
  have tan_iL (x) : tan (iL x) = ChamberDegree.weakIncl t x := by
    unfold iL
    rw [ContinuousLinearMap.comp_apply, tan_leftLift, ChamberDegree.weakLin_weakIncl]
  apply fredholm_incoming (incomingProjector t) (complementProjector t) (comps t) tan r _ _ hr iL (iR t)
    tan_iL (tan_iR t) (fun _ => complementProjector_leftLift t _) (P_iR t)
    (ChamberDegree.weakLin t ∘L tan ∘L minus t) (proj t ∘L tan ∘L plus t)
    (lowMode t) (compact_lowMode t)
  intro x
  change leftLift t (ChamberDegree.weakIncl t (ChamberDegree.weakLin t (tan (minus t x)))) +
    rightLift t (incl t (proj t (tan (plus t x)))) + lowMode t x = x
  rw [← tan_leftLift, ← tan_rightLift, leftLift_tan_minus, leftLift_tan_minus,
    rightLift_tan_plus, rightLift_tan_plus, add_comm (minus t x)]
  exact FullTrace.plus_minus_lowMode t x

end Yamabe.TorusCap.Cigar.Kernel.BoundaryKernel

namespace Yamabe.TorusCap.Cigar.Kernel
open BoundaryKernel

open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole
open Boundary.Collar
open Sobolev OAI.Yamabe.Boundary Dirac

/-! ## Convert fields and traces -/

section Piece
venues U E
variable [CompactSpace U] [DimensionLEFour E]
variable (s : Tube U Tor3) (B : FramedBundle U Tor3 SpinGaugeGroup) (q : Equation U) (A : Connection U AdjointGaugeGroup)

/-- Traces in Bochner coordinates. -/
private abbrev trD' : diracDomain B.bundle (gaugeOrder + 1) →L[ℝ] FullTrace :=
  (Bochner.configurationTrace (gaugeOrder + 1)).toContinuousLinearMap ∘L
    (B.push fullSymbol.ρ).boundaryTrace s (gaugeOrder + 1)
private abbrev trA' : diracTarget B.bundle (gaugeOrder + 1) →L[ℝ] FullTrace :=
  (Bochner.equationTrace (gaugeOrder + 1)).toContinuousLinearMap ∘L
    (B.push fullSymbol.τ).boundaryTrace s (gaugeOrder + 1)

private abbrev dir := fullDirac B.bundle q.solderForm A gaugeOrder
private abbrev adj := fullSymbol.oppositeSobolev gaugeOrder q.solderForm B.bundle (joinedConnection B.bundle q.solderForm A)

variable {s B q A}
include E

omit [FiniteDimensional ℝ E] [MeasurableSpace U] [T2Space U] [SecondCountableTopology U]
    [LocallyCompactSpace U] [BorelSpace U] [Unparameterized U] [RegularModel U ⊤] [CompactSpace U] [DimensionLEFour E] in
private theorem solder (h : CollarCompatible s B q) :
    B.bundle.rotationBundle.SmoothSolder ⊤ q.solderForm :=
  fun x => h.validEquation.solder x (Set.mem_univ x)

omit [MeasurableSpace U] [BorelSpace U] in
/-- Both operator and traces of variations convert via the packing isomorphisms. -/
private theorem packs [HasBoundaryCharts U ⊤] (h : CollarCompatible s B q)
    (ha : B.bundle.adjointGaugeBundle.SmoothConnection ⊤ A) :
    IntertwinesOperatorAndTrace (sobolevAugmentedOperator B.bundle q.solderForm A gaugeOrder)
      (TangentialTrace.coeTrace.symm.toContinuousLinearMap ∘L variationTrace s B (gaugeOrder + 1))
      (dir B q A) (trD' s B) FullTrace.tan :=
  ⟨sobolevDomainIdentification B.bundle q.solderForm (gaugeOrder + 1), sobolevTargetIdentification B.bundle gaugeOrder,
   bijective_sobolevDomainIdentification h.bundle.regular_bundle (solder h), bijective_sobolevTargetIdentification h.bundle.regular_bundle,
   (fun x => DFunLike.congr_fun (full_aug h.bundle.regular_bundle (solder h) ha) x),
   (fun x => congrArg TangentialTrace.coeTrace.symm (h.variationTrace_pack x).symm)⟩

end Piece

variable {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

private abbrev bc (r : CliffordPair SpinGaugeGroup.rotRep S T) (i : Fin 3) : S →L[ℝ] S :=
  (-r.ς (E4.basis 0)) ∘L r.σ (E4.basis i.succ)

private abbrev bh (r : CliffordPair SpinGaugeGroup.rotRep S T) :=
  bhat (bc r) (gaugeOrder + 1)

/-- Intertwining the order-zero multiplier to check compact-remainder conditions
in spectral coordinates rather than bundle packing coordinates. -/
private def Intertwines (r : CliffordPair SpinGaugeGroup.rotRep S T)
    (e : Trace (gaugeOrder + 1) S ≃L[ℝ] FullTrace) (b : FullTrace →L[ℝ] FullTrace) : Prop :=
  ∀ x, e (bh r x) = b (e x)

open Bochner in
private theorem commuteD :
    Intertwines fullSymbol (configurationTrace (gaugeOrder + 1)) (bhat BoundaryFiber.sym (gaugeOrder + 1)) := by
  have key (i) (x : ConfigurationFiber) : packConfiguration (bc fullSymbol i x) = BoundaryFiber.sym i (packConfiguration x) := by
    change packConfiguration (-fullSymbol.ς (E4.basis 0) (fullSymbol.σ (E4.basis i.succ) x)) = _
    rw [map_neg, packConfiguration_neg_zero, neg_neg, packEquation_sigma_succ]
  intro x
  apply Modes.coef_injective
  funext k
  simp only [Bochner.configurationTrace, Modes.mapEquiv_apply, bh, Modes.coef_map,
    coef_bhat, ContinuousLinearEquiv.coe_coe, map_sum, map_smul, key]

open Bochner in
private theorem commuteA :
    Intertwines fullSymbol.flip (equationTrace (gaugeOrder + 1)) (-bhat BoundaryFiber.sym (gaugeOrder + 1)) := by
  have key (i) (x : Bochner.EquationFiber) : packEquation (bc fullSymbol.flip i x) = -BoundaryFiber.sym i (packEquation x) := by
    change packEquation (-fullSymbol.σ (E4.basis 0) (fullSymbol.ς (E4.basis i.succ) x)) = _
    rw [map_neg, packEquation_sigma_zero, packConfiguration_neg_succ]
  intro x
  apply Modes.coef_injective
  funext k
  simp only [Bochner.equationTrace, Modes.mapEquiv_apply, bh, Modes.coef_map,
    neg_apply, Modes.coef_neg, Pi.neg_apply, coef_bhat,
    ContinuousLinearEquiv.coe_coe, map_sum, map_smul, key, smul_neg,
    Finset.sum_neg_distrib]

variable {L X : MeasuredManifold.{0} (Rn 4)} [HasBoundaryCharts L ⊤] [CompactSpace L] [ConnectedSpace L]
  [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
variable {p : Slope} {t : TorusAngles} {qL : Equation L} {q : Equation X}
variable {g : Glue L DiskBundle X Tor3} {b : BundleGluing L DiskBundle X Tor3 SpinGaugeGroup}
variable {A : Connection L AdjointGaugeGroup}

/-! ## Dirac transmission gives primal and adjoint criteria -/

omit [HasBoundaryCharts L.carrier ⊤] [ConnectedSpace L.carrier] [ConnectedSpace X.carrier] in
private theorem criterion_of_dirac
    {AL : Connection L SpinGaugeGroup} {AR : Connection DiskBundle SpinGaugeGroup} {AX : Connection X SpinGaugeGroup}
    {e : Trace (gaugeOrder + 1) S ≃L[ℝ] FullTrace} {v neg pos : FullTrace →L[ℝ] FullTrace}
    (r : CliffordPair SpinGaugeGroup.rotRep S T)
    (h : GluingCompatible g b q)
    (hL : b.left.bundle.SmoothConnection ⊤ AL) (hR : b.right.bundle.SmoothConnection ⊤ AR)
    (hX : b.whole.bundle.SmoothConnection ⊤ AX)
    (hi : Intertwines r e v) (hp : Polar v neg pos) :
    Criterion
      (r.sobolevOperator gaugeOrder (leftEq g b.rotationBundle q).solderForm b.left.bundle AL)
      (r.sobolevOperator gaugeOrder (rightEq g b.rotationBundle q).solderForm b.right.bundle AR)
      (e.toContinuousLinearMap ∘L (b.left.push r.ρ).boundaryTrace g.leftTube (gaugeOrder + 1))
      (e.toContinuousLinearMap ∘L (b.right.push r.ρ).boundaryTrace g.rightTube (gaugeOrder + 1))
      neg pos (r.sobolevOperator gaugeOrder q.solderForm b.whole.bundle AX).index := by
  refine criterion_of_transmission (bh r) e hi hp ?_
  intro Z _ _ _ aL aR test hc hc' jump ht
  exact Transmission.transmission r gaugeOrder h hL hR hX test aL aR ⟨hc, hc'⟩ jump ht

omit [HasBoundaryCharts L.carrier ⊤] [ConnectedSpace L.carrier] [ConnectedSpace X.carrier] in
private theorem criteria
    {AR : Connection DiskBundle AdjointGaugeGroup}
    (hg : GluingCompatible g b q)
    (hA : b.left.bundle.adjointGaugeBundle.SmoothConnection ⊤ A) (hR : b.right.bundle.adjointGaugeBundle.SmoothConnection ⊤ AR) :
    ∃ k k' : ℤ, k + k' = 0 ∧
    (∀ τ, Criterion
      (dir b.left (leftEq g b.rotationBundle q) A) (dir b.right (rightEq g b.rotationBundle q) AR)
      (trD' g.leftTube b.left) (trD' g.rightTube b.right)
      (complementProjector τ) (incomingProjector τ) k) ∧
    (∀ τ, Criterion
      (adj b.left (leftEq g b.rotationBundle q) A) (adj b.right (rightEq g b.rotationBundle q) AR)
      (trA' g.leftTube b.left) (trA' g.rightTube b.right)
      (incomingProjector τ) (complementProjector τ) k') := by
  have hL := joinedConnection_cSm hg.bundle.left.regular_bundle (solder hg.left) hA
  have hR := joinedConnection_cSm hg.bundle.right.regular_bundle (solder hg.right) hR
  have hX := hg.bundle.whole.regular_bundle.smoothConnection_defaultConn
  have he := fullSymbol.index_flip gaugeOrder hg.bundle.whole.regular_bundle (solder hg.whole) hX
  refine ⟨(fullSymbol.sobolevOperator gaugeOrder q.solderForm b.whole.bundle b.whole.bundle.defaultConn).index,
    (fullSymbol.flip.sobolevOperator gaugeOrder q.solderForm b.whole.bundle b.whole.bundle.defaultConn).index,
    by rw [he, add_neg_cancel], ?_, ?_⟩
  · intro τ
    exact criterion_of_dirac fullSymbol hg hL hR hX commuteD (polar τ)
  · intro τ
    exact criterion_of_dirac fullSymbol.flip hg hL hR hX commuteA (polar τ).dual

private theorem nonres (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z) :
    t.res = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have := Spinor.gauge_gauge (t.diag ^ p.multiplicity) (Spinor.mk fun _ => 1) w
  rw [map_pow DiagonalTorus.gauge, ht, Spinor.gauge_z, map_pow,
    TorusAngles.mem_res_iff.mp hw, one_pow] at this
  norm_num at this

/-! ## Assemble the two conclusions -/

omit [ConnectedSpace L.carrier] [ConnectedSpace X.carrier] in
public theorem sector_bvp
    (hg : GluingCompatible g b q) (hl : leftEq g b.rotationBundle q = qL)
    (hr : rightEq g b.rotationBundle q = DiskBundle.equation p)
    (htube : g.rightTube = DiskBundle.tube p) (hb : b.right = DiskBundle.framedSpinBundle p t)
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
    (hA : b.left.bundle.adjointGaugeBundle.SmoothConnection ⊤ A) :
    let augL := sobolevAugmentedOperator b.left.bundle qL.solderForm A gaugeOrder
    let augR := sobolevAugmentedOperator (DiskBundle.framedSpinBundle p t).bundle (DiskBundle.equation p).solderForm (DiskBundle.referenceConnection t) gaugeOrder
    let tL := TangentialTrace.coeTrace.symm.toContinuousLinearMap ∘L variationTrace g.leftTube b.left (gaugeOrder + 1)
    let tR := TangentialTrace.coeTrace.symm.toContinuousLinearMap ∘L variationTrace (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) (gaugeOrder + 1)
    (∀ τ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      (r : TangentialTrace × TangentialTrace →L[ℝ] Z),
      (r ∘L (ChamberDegree.weakIncl τ).prodMap (Cigar.incl τ)).IsFredholm →
      ((augL.prodMap augR).prod (r ∘L tL.prodMap tR)).IsFredholm) ∧
    Function.Bijective (augR.prod (Cigar.proj t ∘L tR)) := by
  have hL := hg.left
  rw [hl] at hL
  have hR := hg.right
  rw [hr, htube, hb] at hR
  have ha : (DiskBundle.framedSpinBundle p t).bundle.adjointGaugeBundle.SmoothConnection ⊤ (DiskBundle.referenceConnection t) := (DiskBundle.xSm_referenceConfiguration t).A
  have ha' : b.right.bundle.adjointGaugeBundle.SmoothConnection ⊤ (DiskBundle.referenceConnection t) := by rw [hb]; exact ha
  obtain ⟨k, k', sum, primal, dual⟩ := criteria hg hA ha'
  rw [hl, hr, htube, hb] at primal dual
  have left := packs hL hA
  have right := packs hR ha
  intro augL augR tL tR
  constructor
  · intro τ Z _ _ _ r hr
    have incoming := incoming_test τ r hr
    exact left.fredholm right (primal τ _ incoming).1
  · have hU := Bundle.compact_lower (hL.bundle.regular_bundle.push fullSymbol.ρ) (Nat.lt_succ_self gaugeOrder)
    have hV := Bundle.compact_lower (hL.bundle.regular_bundle.push fullSymbol.τ) (Nat.lt_succ_self gaugeOrder)
    apply right.bijective
    refine mass_bridge (row := Cigar.proj t ∘L FullTrace.tan) (primal t) (dual t) sum hU hV (comps t)
      (P_iR t) (row_iR t) (iR_row_P t) ?_ ?_ ?_
    · intro x y h₁ h₂ hx hy
      exact Bochner.ker_left hL hg.glue.covers_left g.leftTube_side hA gaugeOrder x y h₁ h₂ (orthogonal t hx hy)
    · intro x h hx
      apply Bochner.capKer_packConfiguration ht (nonres ht) x h
      simp only [ContinuousLinearMap.comp_apply, Cigar.proj_apply,
        Prod.mk_eq_zero] at hx
      exact hx
    · intro y h hy
      exact Bochner.capKer_packEquation ht y h (adj_bd t hy)

end Yamabe.TorusCap.Cigar.Kernel

end
end OAI
