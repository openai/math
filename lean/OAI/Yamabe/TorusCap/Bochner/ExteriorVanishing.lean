module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Tube.Covers
public import OAI.Yamabe.Dirac.SobolevOperators
public import OAI.Yamabe.Gauge.AugmentedEquation
public import OAI.Yamabe.Manifolds.FramedBundle.NormalJets
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.TorusCap.Bochner.Algebra
import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
import OAI.Yamabe.TorusCap.Boundary.CollarStandardCoframeIdentities
import OAI.Yamabe.Dirac.SymbolAlgebra
import OAI.Yamabe.Dirac.FirstOrder
import OAI.Yamabe.Dirac.Fredholm
import OAI.Yamabe.Gauge.SmoothAugmentation
import OAI.Yamabe.Boundary.TraceBasic
import OAI.Yamabe.Manifolds.FramedBundle.BoundaryTrace
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Elliptic.Adjoint
import OAI.Yamabe.Localization.TorusDivergence
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Solder.OrientationRegularity
import OAI.Yamabe.Manifolds.FramedBundle.Basic
import OAI.Yamabe.Monopole.SpinOriented
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Tube.Domains
import OAI.Yamabe.Manifolds.Bundle.VectorSections

namespace OAI

/-!
# The exterior massive kernels vanish

Apply the Green divergence identity, using L² orthogonality of
the trivialized traces. Also a few Sobolev helpers.
-/

set_option autoImplicit false

namespace Yamabe.TorusCap.Bochner.KernelIdentity

open Yamabe Manifolds Monopole Gauge OAI.Yamabe.Boundary Sobolev Boundary.Collar MeasureTheory
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
include E
variable [CompactSpace X] [DimensionLEFour E]

variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X} {A : Connection X AdjointGaugeGroup}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [DimensionLEFour E] in
private theorem smoothSolder_solderForm (h : CollarCompatible t B q) :
    B.bundle.rotationBundle.SmoothSolder ⊤ q.solderForm :=
  fun x => h.validEquation.solder x (Set.mem_univ _)

section
variable {S T : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {m : ℕ} [HighOrder m]

omit [MeasurableSpace X] [BorelSpace X] in
public theorem trace_eval (h : CollarCompatible t B q)
    (ρ : SpinGaugeGroup →G (S ≃L[ℝ] S)) (e : S ≃L[ℝ] BoundaryFiber)
    (x : (B.bundle.push ρ).SobolevSections m) (z : Tor3) :
    (Modes.mapEquiv e ((B.push ρ).boundaryTrace t _ x)).eval z =
      e ((B.push ρ).inTubeFrame t x (0,z)) := by
  rw [Modes.mapEquiv_apply, Trace.eval_map_hi]
  exact congrArg e (FramedBundle.eval_boundaryTrace h.tube (h.bundle.push ρ) x z)

omit [MeasurableSpace X] [BorelSpace X] in
public theorem reg2 (h : CollarCompatible t B q)
    (ρ : SpinGaugeGroup →G (S ≃L[ℝ] S)) (x : (B.bundle.push ρ).SobolevSections m) :
    (B.bundle.push ρ).SmoothSection 2 x := by
  refine x.property.smoothSection (h.bundle.push ρ).regular_bundle ?_
  exact_mod_cast Nat.le_trans (by decide : 2 + 4 ≤ 16) (high_order m)

omit [MeasurableSpace X] [BorelSpace X] in
public theorem raw_H (h : CollarCompatible t B q)
    (ha : B.bundle.adjointGaugeBundle.SmoothConnection ⊤ A)
    (r : Dirac.CliffordAction SpinGaugeGroup.rotRep S T)
    (x : (B.bundle.push r.ρ).SobolevSections (m+1)) :
    (r.sobolevOperator m q.solderForm B.bundle (joinedConnection B.bundle q.solderForm A) x).val =
      r.operator q.solderForm B.bundle (joinedConnection B.bundle q.solderForm A) x :=
  r.H_apply m h.bundle.regular_bundle (smoothSolder_solderForm h) (joinedConnection_cSm h.bundle.regular_bundle (smoothSolder_solderForm h) ha) x

omit [LocallyCompactSpace X] [DimensionLEFour E] [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] in
/-- The integral of the flux divergence for the coupled massive kernel
is the sum of squares. -/
private theorem massive
    {g : Riemannian X} {P : VectorBundle X S} {Q : VectorBundle X T}
    {h : X → Gram S} {k : X → Gram T}
    {D : (X → S) → X → T} {σ : X → (E →L[ℝ] ℝ) → S → T}
    {D' : (X → T) → X → S} {σ' : X → (E →L[ℝ] ℝ) → T → S}
    (a : Elliptic.Adjoint g P Q h k D σ D' σ')
    {u : X → S} {v : X → T} (hu : P.SmoothSection 1 u) (hv : Q.SmoothSection 1 v)
    (hD : D u = v) (hD' : D' v = -u)
    (hz : (∫ x, divergence g (Elliptic.flux k σ u v) x ∂g.volumeMeasure) = 0) :
    u = 0 ∧ v = 0 := by
  have hu0 := hu.of_le (by decide : (0 : ℕ∞) ≤ 1)
  have hv0 := hv.of_le (by decide : (0 : ℕ∞) ≤ 1)
  have scalar (x : X) :
      divergence g (Elliptic.flux k σ u v) x = k x (v x) (v x) + h x (u x) (u x) := by
    rw [← a.green (hu x) (hv x), hD, hD', Pi.neg_apply, map_neg, sub_neg_eq_add]
  simp_rw [scalar] at hz
  rw [integral_add (Elliptic.integrable_gram a.hg a.hQ a.hk hv0 hv0)
    (Elliptic.integrable_gram a.hg a.hP a.hh hu0 hu0)] at hz
  change Elliptic.l2Pairing g k v v + Elliptic.l2Pairing g h u u = 0 at hz
  have hpu := Elliptic.l2Pairing_self_pos a.hg a.hP a.hh hu0
  have hpv := Elliptic.l2Pairing_self_pos a.hg a.hQ a.hk hv0
  rcases eq_or_ne v 0 with rfl | hn
  · rw [Elliptic.l2Pairing_zero_left, zero_add] at hz
    exact ⟨Classical.byContradiction (fun hn => (hpu hn).ne' hz), rfl⟩
  · have : 0 ≤ Elliptic.l2Pairing g h u u := by
      rcases eq_or_ne u 0 with rfl | hn
      · simp
      · exact (hpu hn).le
    exact False.elim ((add_pos_of_pos_of_nonneg (hpv hn) this).ne' hz)
end

omit E in
private theorem frame_pair (k : SpinGaugeGroup) (u : ConfigurationFiber) (v : EquationFiber) :
    fullSymbol.h (fullSymbol.σ (SpinGaugeGroup.rotRep k E4.e0) u) v =
      ⟪packConfiguration ((fullSymbol.ρ k).symm u), packEquation ((fullSymbol.τ k).symm v)⟫ := by
  rw [← packEquation_sigma_zero, inner_packEquation, ← fullSymbol.adj.iso' k
    (fullSymbol.σ (E4.basis 0) _), ← fullSymbol.sym.equiv,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [DimensionLEFour E] in
private theorem normal_pair (h : CollarCompatible t B q)
    (u : X → ConfigurationFiber) (v : X → EquationFiber) (z : Tor3)
    (w : E)
    (hw : ∀ ξ : E →L[ℝ] ℝ, ξ w =
      fullSymbol.h (fullSymbol.principalSymbol q.solderForm (t.centralSlice z) ξ (u (t.centralSlice z))) (v (t.centralSlice z))) :
    q.solderForm.metric (t.centralSlice z) w (diffWithin t t.domain (0,z) (1,0)) =
      ⟪packConfiguration ((B.push fullSymbol.ρ).inTubeFrame t u (0,z)), packEquation ((B.push fullSymbol.τ).inTubeFrame t v (0,z))⟫ := by
  have hwth := h.equation_on_collar.theta (0,z) (t.centralSlice_domain z) (Hexagonal.col 0)
  rw [Hexagonal.frameL_col] at hwth
  have hwth' : q.solderForm (t.centralSlice z) (diffWithin t t.domain (0,z) (1,0)) =
      SpinGaugeGroup.rotRep (B.frame (0,z)) E4.e0 := hwth
  unfold Dirac.CliffordAction.principalSymbol at hw
  rw [Solder.metric_apply, (IsGram.std E4).symm, ← Solder.metric_apply, hw,
    Dirac.principalSymbol_of_flat _ ((smoothSolder_solderForm h) _).isInvertible, hwth']
  exact frame_pair _ _ _

omit [DimensionLEFour E] in
private theorem massive_raw
    (h : CollarCompatible t B q) (hc : t.Covers) (ha : B.bundle.adjointGaugeBundle.SmoothConnection ⊤ A)
    (u : X → ConfigurationFiber) (v : X → EquationFiber)
    (hu : (B.bundle.push fullSymbol.ρ).SmoothSection 1 u) (hv : (B.bundle.push fullSymbol.τ).SmoothSection 1 v)
    (hD : fullSymbol.operator q.solderForm B.bundle (joinedConnection B.bundle q.solderForm A) u = v)
    (hD' : fullSymbol.neg q.solderForm B.bundle (joinedConnection B.bundle q.solderForm A) v = -u)
    (hz : (∫ z, ⟪packConfiguration ((B.push fullSymbol.ρ).inTubeFrame t u (0,z)),
      packEquation ((B.push fullSymbol.τ).inTubeFrame t v (0,z))⟫) = 0) :
    u = 0 ∧ v = 0 := by
  have hp := h.bundle.regular_bundle
  have ht := smoothSolder_solderForm h
  have ad := fullSymbol.adj.adjoint hp ht (joinedConnection_cSm hp ht ha) (joinedConnection_isLC (A := A) hp ht)
  apply massive ad hu hv hD hD'
  let V := Elliptic.flux (fun _ => fullSymbol.h) (fullSymbol.principalSymbol q.solderForm) u v
  have hV : (tangentBundle X).SmoothSection 1 V := fun x => ad.op.flux_regular ad.hP ad.hQ ad.hk (hu x) (hv x)
  change (∫ x, divergence q.solderForm.metric V x ∂q.solderForm.metric.volumeMeasure) = 0
  rw [Yamabe.Localization.Seam.ChernWeil.integral_divg (Solder.Regular.orient ht) h.tube hc
    (h.equation_on_collar.pos h.tube) ad.hg h.equation_on_collar.metric hV]
  apply mul_eq_zero_of_right
  refine Eq.trans (congrArg (fun f : Tor3 → ℝ => ∫ z, f z) ?_) hz
  funext z
  exact normal_pair h u v z _ (ad.op.eval_flux ad.hP ad.hQ _ u v (t.centralSlice z))

public theorem ker_left {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup}
    {q : Equation X} {A : Connection X AdjointGaugeGroup}
    (h : CollarCompatible t B q) (hc : t.Covers) (_hs : t.side = .neg) (ha : B.bundle.adjointGaugeBundle.SmoothConnection ⊤ A)
    (m : ℕ) [HighOrder m]
    (x : (B.bundle.push fullSymbol.ρ).SobolevSections (m+1))
    (y : (B.bundle.push fullSymbol.τ).SobolevSections (m+1))
    (hx : fullSymbol.sobolevOperator m q.solderForm B.bundle (joinedConnection B.bundle q.solderForm A) x = (B.bundle.push fullSymbol.τ).lower _ _ y)
    (hy : fullSymbol.oppositeSobolev m q.solderForm B.bundle (joinedConnection B.bundle q.solderForm A) y = -(B.bundle.push fullSymbol.ρ).lower _ _ x)
    (ht :
      let u := configurationTrace _ ((B.push fullSymbol.ρ).boundaryTrace t _ x)
      let v := equationTrace _ ((B.push fullSymbol.τ).boundaryTrace t _ y)
      (∫ z, ⟪u.eval z, v.eval z⟫) = 0) :
    x = 0 ∧ y = 0 := by
  have hx' : fullSymbol.operator q.solderForm B.bundle (joinedConnection B.bundle q.solderForm A) x = y.val := by
    rw [← raw_H h ha fullSymbol.toCliffordAction x, hx]
    exact Bundle.lower_val (h.bundle.push fullSymbol.τ).regular_bundle (Nat.le_succ _) y
  have hy' : fullSymbol.neg q.solderForm B.bundle (joinedConnection B.bundle q.solderForm A) y = -x.val :=
    (raw_H h ha fullSymbol.flip.toCliffordAction y).symm.trans
      ((congrArg HilbertSections.val hy).trans (congrArg Neg.neg
        (Bundle.lower_val (h.bundle.push fullSymbol.ρ).regular_bundle (Nat.le_succ _) x)))
  dsimp only [configurationTrace, equationTrace] at ht
  simp_rw [trace_eval h] at ht
  obtain ⟨u, v⟩ := massive_raw h hc ha x y
    ((reg2 h fullSymbol.ρ x).of_le (by decide))
    ((reg2 h fullSymbol.τ y).of_le (by decide))
    hx' hy' ht
  exact ⟨HilbertSections.val_injective u, HilbertSections.val_injective v⟩

end Yamabe.TorusCap.Bochner.KernelIdentity

end OAI
