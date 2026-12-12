module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import OAI.Yamabe.Manifolds.Bundle.Combined
public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.Gauge.DiracRepresentation
public import OAI.Yamabe.Dirac.CliffordIndexDef
public import OAI.Yamabe.Manifolds.Solder.FrameConnection
public import OAI.Yamabe.Manifolds.MeasuredManifold
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.Yamabe.Manifolds.ClosedOneForms
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Monopole.SpinOriented
import OAI.Yamabe.AntiSelfDual.Operators
import OAI.Yamabe.Dirac.FirstOrder
import OAI.Yamabe.Gauge.SmoothAugmentation
import OAI.Yamabe.Dirac.CliffordIndex
import OAI.Yamabe.Elliptic.Adjoint
import OAI.Yamabe.Manifolds.Alternating.LowDegree
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.CovariantExterior
import OAI.Yamabe.Manifolds.FormWedge
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Orientation.Stokes
import OAI.Yamabe.Manifolds.Solder.Integral
import OAI.Yamabe.Manifolds.Solder.OrientationRegularity
import OAI.Yamabe.Manifolds.Solder.Smooth
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Density.MetricMeasure

/-!
# Kernel of the untwisted anti-self-dual operator

For the flat gauge connection on a simply connected closed four-manifold, a kernel element is
closed and admits a primitive. Integration by parts shows it vanishes, so the index is
nonpositive.
-/

namespace OAI

namespace Yamabe.Index

open Manifolds Monopole Gauge

venue X E4
variable [CompactSpace X] [Boundaryless X]

open Set MeasureTheory
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem asd_density (F : Alternating E4 V 2) (h : DualityComponents.plus F = 0) :
    - Alternating.wedge (Gram.std V) F F E4.basis = ‖DualityComponents.minus F‖ ^ 2 / 2 := by
  have e := DualityComponents.plus_sq_sub_minus_sq F
  rw [h, norm_zero] at e
  rw [Alternating.wedge_two_two]
  simp only [Gram.std_apply]
  rw [real_inner_comm _ (F ![E4.basis 1, E4.basis 2]),
      real_inner_comm _ (F ![E4.basis 1, E4.basis 3]),
      real_inner_comm _ (F ![E4.basis 2, E4.basis 3])]
  linear_combination e / 2

private theorem exteriorDerivative_eq_zero
    {P : Bundle X SO4} {θ : Solder X E4} (hθ : P.SmoothSolder ⊤ θ)
    {α : Form X V 1} (hα : (Bundle.forms 1 1).SmoothSection 2 α)
    (h : ∀ x, DualityComponents.plus (Alternating.pull (θ x).inverse (exteriorDerivative α x)) = 0) : exteriorDerivative α = 0 := by
  -- Integrate dα ∧ dα by Stokes
  let β : Form X ℝ 3 := fun x => Alternating.wedge (Gram.std V) (α x) (exteriorDerivative α x)
  have h₁ := hα.of_le (show (1 : ℕ∞) ≤ 2 by decide)
  have h₂ : (Bundle.forms 1 2).SmoothSection 1 (exteriorDerivative α) := Bundle.SmoothSection.exteriorDerivative hα
  have hβ : (Bundle.forms 1 3).SmoothSection 1 β :=
    fun x => Bundle.SmoothSectionWithin.alternatingTensors_wedge_one (L := fun _ => Gram.std V)
      (p := 1) (q := 2) (P := tangentBundle X) (α := α) (β := exteriorDerivative α) (h₁ x) (h₂ x) smoothWithin_const
  let f := - θ.topScalar (exteriorDerivative β)
  have hf : Continuous f := by
    apply Continuous.neg
    apply Smooth.continuous (n := 0)
    intro x
    exact ((hθ x).of_le le_top).smoothWithin_topScalar (Bundle.SmoothSection.exteriorDerivative (n := 0) hβ x)
  have hi : ∫ x, f x ∂θ.metric.volumeMeasure = 0 := by
    simp only [f, Pi.neg_apply, integral_neg, hθ.integral_topScalar]
    rw [Orientation.stokes_zero (by simp [E4]) hθ.orient hβ (HasCompactSupport.of_compactSpace _),
      neg_zero]
  -- Density of dβ is minus half a squared norm, so vanishes
  let F x := Alternating.pull (θ x).inverse (exteriorDerivative α x)
  have hd (x : X) : f x = ‖DualityComponents.minus (F x)‖ ^ 2 / 2 := by
    have e : exteriorDerivative β x = Alternating.wedge (Gram.std V) (exteriorDerivative α x) (exteriorDerivative α x) := by
      rw [show exteriorDerivative β x = _ from exteriorDerivative_wedge (h₁ x) (h₂ x) (Gram.std V), exteriorDerivative_exteriorDerivative (hα x)]
      simp
    change - Alternating.pull (θ x).inverse (exteriorDerivative β x) E4.basis = _
    rw [e, Alternating.pull_wedge]
    exact asd_density _ (h x)
  funext x
  have := hθ.metric.isLocallyFiniteMeasure
  have := hθ.metric.isOpenPosMeasure
  have hz : f x = 0 := by
    by_contra hn
    apply ne_of_gt _ hi
    apply hf.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) _ hn
    intro y
    rw [hd, Pi.zero_apply]
    positivity
  have hm : DualityComponents.minus (F x) = 0 := by simpa [hd] using hz
  have hF : F x = 0 := by
    have hp : DualityComponents.plus (F x) = 0 := h x
    rw [← DualityComponents.ofPlus_add_ofMinus (F x), hp, hm, map_zero, map_zero, add_zero]
  have hp := congrArg (Alternating.pull (θ x)) hF
  dsimp only [F] at hp
  rwa [← Alternating.pull_comp,
    (hθ x).isInvertible.inverse_comp_self, Alternating.pull_id, Alternating.pull_zero] at hp

private theorem untwistedASD_ker_eq_bot [SimplyConnectedSpace X]
    {B : Bundle X SpinGaugeGroup} {θ : Solder X E4} {A : Connection X SpinGaugeGroup}
    (hB : B.Regular ⊤) (hθ : B.rotationBundle.SmoothSolder ⊤ θ) (hA : B.SmoothConnection ⊤ A)
    (hlc : Dirac.LeviCivitaCompatible SpinGaugeGroup.rotRep θ B A)
    (hb : B.push SpinGaugeGroup.adGauge = 1) (hc : Connection.push SpinGaugeGroup.adGauge A = 0)
    {u : X → AntiSelfDual.Source GaugeAlgebra} (hu : (B.push asdSymbol.ρ).SmoothSection ⊤ u)
    (hop : asdSymbol.operator θ B A u = 0) :
    u = 0 := by
  let a := fun x => u x ∘L θ x
  change ((B.push SpinGaugeGroup.rotRep).hom (B.push SpinGaugeGroup.adGauge)).SmoothSection ⊤ u at hu
  have ha : ((tangentBundle X).hom (B.push SpinGaugeGroup.adGauge)).SmoothSection ⊤ a := hu.clm_comp hθ.smoothSection
  have ea (x : X) : a x ∘L (θ x).inverse = u x := by
    rw [show a x = u x ∘L θ x from rfl, ContinuousLinearMap.comp_assoc,
      (hθ x).isInvertible.self_comp_inverse, ContinuousLinearMap.comp_id]
  let α : Form X GaugeAlgebra 1 := fun x => Alternating.of1 (a x)
  have hα : (Bundle.forms 1 1).SmoothSection ⊤ α := by
    rw [hb] at ha
    exact fun x => (ha x).alternatingTensors_of1
  -- First row d⁺
  have hcl : exteriorDerivative α = 0 := by
    apply exteriorDerivative_eq_zero hθ (hα.of_le le_top)
    intro x
    have e := AntiSelfDual.operatorWithin_fst (r := SpinGaugeGroup.rot) (ρ := SpinGaugeGroup.adGauge) (mem_univ x) uniqueDiffOnLeaves_univ
      (hB x) (hθ x) (hlc x) (ha.of_le le_top x)
    rw [funext ea, hb, hc, Bundle.covariantExteriorWithin_trivial_zero] at e
    exact e.symm.trans (congrArg Prod.fst (congrFun hop x))
  -- Therefore u is a gradient
  obtain ⟨f, hf, hdf⟩ := exists_primitive α (hα.of_le le_top) hcl
  have hf' : (B.push SpinGaugeGroup.adGauge).SmoothSection 1 f := by
    rw [hb]
    exact hf
  have hg : gradientSymbol.operator θ B A f = -u := by
    funext x
    have e := AntiSelfDual.operatorWithin_grad θ SpinGaugeGroup.adGauge B A f univ x
    rw [hb, hc, Bundle.one_covariantDerivativeWithin_zero_conn, ← diff, hdf] at e
    exact e.trans (congrArg Neg.neg (ea x))
  -- Second row: orthogonality to gradients
  have hn : gradientSymbol.neg θ B A u = 0 := by
    funext x
    exact (AntiSelfDual.operatorWithin_snd θ SpinGaugeGroup.rot SpinGaugeGroup.adGauge B A u univ x).symm.trans
      (congrArg Prod.snd (congrFun hop x))
  have hadj := gradientSymbol.adj.adjoint hB hθ hA hlc
  have ed : Elliptic.l2Pairing θ.metric (fun _ => gradientSymbol.h) (gradientSymbol.operator θ B A f) u =
      Elliptic.l2Pairing θ.metric (fun _ => gradientSymbol.g) f (gradientSymbol.neg θ B A u) :=
    hadj.l2Pairing_eq hf' (hu.of_le le_top)
  rw [hg, hn, Elliptic.l2Pairing_neg_left, Elliptic.l2Pairing_zero_right, neg_eq_zero] at ed
  by_contra hne
  exact (Elliptic.l2Pairing_self_pos hadj.hg hadj.hQ hadj.hk (hu.of_le le_top) hne).ne' ed

/-- With trivial gauge bundle on a simply connected manifold,
the index contribution of the AntiSelfDual block is nonpositive. -/
public theorem untwistedASD_index_nonpos [SimplyConnectedSpace X] {B : Bundle X SpinGaugeGroup}
    {θ : Solder X E4}
    (hB : B.Regular ⊤) (ha : B.adjointGaugeBundle = 1) (hθ : B.rotationBundle.SmoothSolder ⊤ θ) :
    asdSymbol.index B θ ≤ 0 := by
  let A := joinedConnection B θ 0
  have h0 : B.adjointGaugeBundle.SmoothConnection ⊤ 0 := by
    rw [ha]
    exact fun _ => Bundle.smoothConnectionWithin_one_zero
  have hA : B.SmoothConnection ⊤ A := joinedConnection_cSm hB hθ h0
  have hlc := joinedConnection_isLC (A := 0) hB hθ
  have hb : B.push SpinGaugeGroup.adGauge = 1 := by
    change B.adjointGaugeBundle.push (Lie.Ad AdjointGaugeGroup) = 1
    rw [ha]
    exact Bundle.push_one _
  have hc : Connection.push SpinGaugeGroup.adGauge A = 0 := by
    unfold A joinedConnection
    rw [SpinGaugeGroup.adGauge, Connection.push_comp, push_adj_joinConn, Connection.push_zero]
  have hker : Elliptic.smoothKernel (B.push asdSymbol.ρ) (asdSymbol.operator θ B A) = ⊥ :=
    le_bot_iff.mp <| Submodule.span_le.mpr <| by
      rintro u ⟨hu, hop⟩
      exact untwistedASD_ker_eq_bot hB hθ hA hlc hb hc hu hop
  rw [asdSymbol.index_kernel hB hθ hA (push_rot_joinConn _ _), hker, finrank_bot]
  exact sub_nonpos.mpr (by simp)

end Yamabe.Index

end OAI
