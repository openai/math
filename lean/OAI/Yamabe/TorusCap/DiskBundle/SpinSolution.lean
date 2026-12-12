module
public import OAI.Yamabe.TorusCap.DiskBundle.SpinCompatibility
public import OAI.Yamabe.TorusCap.DiskBundle.SpinFlatReference
public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import OAI.Yamabe.TorusCap.BoundaryFieldReference
import OAI.Yamabe.Monopole.EquationAlgebra
import OAI.Yamabe.TorusCap.DiskBundle.Space
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Lie.LogDerivative
import OAI.Yamabe.TorusCap.DiskBundle.SpinVertical
import OAI.Yamabe.TorusCap.SpinGeometry.SpinAxialIdentities
import Mathlib.Tactic.Group
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform

/-! Reference solution, collar normalization and gauge extensions. -/

namespace OAI

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open SpinBundle
open Yamabe.Manifolds Yamabe.Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Boundary.Collar

section

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem pot_formula {T : Tube X Tor3} {F : FramedBundle X Tor3 SpinGaugeGroup}
    {q : Equation X}
    (h : CollarCompatible T F q) (c : Configuration X)
    {z : Cyl} (hz : z ∈ T.domain) (v : TangentFiber Cyl) :
    (F.bundle.pull T.embedding).potentialWithin F.frame (Connection.pullWithin T.embedding T.domain (q.conn c.A)) T.domain z v =
      (0, (cutConfig T F c).A z v) := by
  let A := Connection.pullWithin T.embedding T.domain (q.conn c.A)
  let D := (F.bundle.pull T.embedding).potentialWithin F.frame A T.domain
  have hw : (F.bundle.pull T.embedding).SmoothBundleMapWithin 1 1 F.frame⁻¹ T.domain z :=
    ((h.bundle.smooth_frame z hz).of_le le_top).smoothBundleMapWithin.inv
  apply Prod.ext
  · have alpha : Connection.push SpinGaugeGroup.rot A = Connection.pullWithin T.embedding T.domain q.rotationConnection := by
      unfold Connection.push
      rw [SpinGaugeGroup.dLie_rot]
      rfl
    have fr : SpinGaugeGroup.rot ∘ F.frame⁻¹ = F.rotationBundle.frame⁻¹ :=
      funext fun _ => map_inv SpinGaugeGroup.rot _
    have e := Bundle.gaugeWithin_push SpinGaugeGroup.rot hz T.uniqueDiffOnLeaves_domain hw A
    rw [Bundle.push_one, alpha, fr] at e
    change (cutQ T F.rotationBundle q).rotationConnection z = Connection.push SpinGaugeGroup.rot D z at e
    rw [h.equation_on_collar.alpha hz, Connection.push, SpinGaugeGroup.dLie_rot] at e
    exact DFunLike.congr_fun e.symm v
  · have adj : Connection.push SpinGaugeGroup.adj A = Connection.pullWithin T.embedding T.domain c.A := by
      unfold Connection.push
      rw [SpinGaugeGroup.dLie_adj]
      rfl
    have e := Bundle.gaugeWithin_push SpinGaugeGroup.adj hz T.uniqueDiffOnLeaves_domain hw A
    rw [adj] at e
    change (cutConfig T F c).A z = Connection.push SpinGaugeGroup.adj D z at e
    rw [Connection.push, SpinGaugeGroup.dLie_adj] at e
    exact DFunLike.congr_fun e.symm v

end

private theorem da {p : Slope} (good : (tube p).Regular)
    {z : Cyl} (hz : z ∈ (tube p).domain) (v : TangentFiber Cyl)
    {L : Cyl → ℝ} (hL : SmoothAt 1 L z)
    (eL : ∀ w : Cyl, (L w : UnitAddCircle) = p.multiplicity • w.2 1) :
    (diffWithin (tube p).embedding (tube p).domain z v).2.1 = v.2 0 + Manifolds.diff L z v := by
  let q : ℝ → UnitAddCircle := fun x => x
  have hq : Smooth 1 q := smooth_coe_circle
  have dq {f : Cyl → ℝ} (hf : SmoothAt 1 f z) :
      Manifolds.diff (q ∘ f) z v = Manifolds.diff f z v := by
    rw [diff_comp hq.smoothAt hf]
    unfold q
    rw [diff_coe_circle]
    rfl
  obtain ⟨X, hX, eX⟩ := (show SmoothAt 1 (fun w : Cyl => w.2 0) z from smoothAt_snd.apply 0).lift_circle
  change _ = q ∘ X at eX
  have dX : Manifolds.diff X z v = v.2 0 := by
    rw [← dq hX, ← eX, diff_pi_apply (show SmoothAt 1 (fun w : Cyl => w.2) z from smoothAt_snd) (0 : Fin 3), diff_prod2]
    rfl
  have ea : firstAngle ∘ (tube p).embedding = q ∘ (fun w => X w + L w) := by
    funext w
    change w.2 0 + p.multiplicity • w.2 1 = _
    rw [Function.comp_apply]
    unfold q
    rw [AddCircle.coe_add, eL]
    exact congrArg (· + _) (congrFun eX w)
  calc
    _ = diffWithin (firstAngle ∘ (tube p).embedding) (tube p).domain z v := by
      rw [diffWithin_comp_smoothAt hz (tube p).uniqueDiffOnLeaves_domain smooth_a.smoothAt
          ((good.smoothOn z hz).of_le le_top), DiskBundle.diff_a]
      rfl
    _ = Manifolds.diff (fun w => X w + L w) z v := by
      rw [ea, diffWithin_eq_diff hz (tube p).uniqueDiffOnLeaves_domain (hq.comp_smoothAt (hX.add hL)), dq (hX.add hL)]
    _ = _ := by
      let add : (ℝ × ℝ) →L[ℝ] ℝ := .fst ℝ ℝ ℝ + .snd ℝ ℝ ℝ
      have h : Smooth 1 add := smooth_iff.mpr add.contDiff
      change Manifolds.diff (add ∘ fun w => (X w, L w)) z v = _
      rw [diff_comp h.smoothAt (hX.prodMk hL), diff_selfModel, add.fderiv,
        diff_prodMk hX hL, ← dX]
      rfl

private theorem ad_fix (t : TorusAngles) (r v : ℝ) :
    Lie.Ad GaugeGroup ((axialTransport t r)⁻¹) (v • ((2 * Real.pi) • TorusAngles.lie t)) =
      v • ((2 * Real.pi) • TorusAngles.lie t) := by
  have s : SmoothAt 1 (fun x => (axialTransport t x)⁻¹) r :=
    ((smooth_axialTransport t).of_le le_top).ginv.smoothAt
  have e := Lie.logDerivative_inv_apply s v
  simp only [inv_inv, leftD_axialTransport, leftD_axialTransport_inv, neg_smul, map_neg, neg_neg] at e
  exact e.symm

private theorem center_eq (t : TorusAngles) (i : Fin 3) :
    Hexagonal.e i 0 • ((-(2 * Real.pi)) • TorusAngles.lie t) = (flatReference t).connection i := by
  fin_cases i
  · change Hexagonal.e 0 0 • _ = (flatReference t).connection 0
    simp only [Hexagonal.e_zero, a_center, Pi.single_eq_same, Matrix.cons_val_zero, smul_smul]
    ring_nf
  · simp [Hexagonal.e_one]
  · simp [Hexagonal.e_two]

theorem op_referenceConfiguration (p : Slope) (t : TorusAngles) : (equation p).operator 1
    (referenceConfiguration t) = 0 := by
  funext x
  apply (Equation.operatorWithin_eq_zero ..).mpr
  rw [referenceConfiguration_v, Equation.diracWithin_zero, equation_rx, Pi.zero_apply, Spinor.moment_zero]
  refine ⟨?_, rfl⟩
  rw [Equation.FplusWithin, ← Bundle.curvature, curvature_referenceConfiguration, Solder.sd]
  exact map_zero _

theorem cutConfig_referenceConfiguration_v (p : Slope) (t : TorusAngles) :
    (cutConfig (tube p) (framedSpinBundle p t) (referenceConfiguration t)).v = 0 := by
  unfold cutConfig Bundle.actWithin Configuration.pullW
  rw [Configuration.pair_v, Configuration.pair_v, referenceConfiguration_v]
  funext x
  exact map_zero _

variable {p : Slope} {t : TorusAngles} {k : GaugeGroup}
variable (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
include ht

theorem cutG_sym (hk : Commute (DiagonalTorus.gauge t.diag) k)
    {z : Cyl} (_hz : z ∈ (tube p).domain) :
    gaugeLocal (tube p) (framedSpinBundle p t) (sym t k) z =
      SpinGaugeGroup.gauge (axialSymmetry t k (z.2 0)) := by
  obtain ⟨x, hx⟩ := show ∃ x : ℝ, (x : UnitAddCircle) = z.2 0 from ⟨_, coe_circleLog _⟩
  obtain ⟨y, hy⟩ := show ∃ y : ℝ, (y : UnitAddCircle) = z.2 1 from ⟨_, coe_circleLog _⟩
  change (collar p t (z.2 1))⁻¹ *
    SpinGaugeGroup.gauge (axialSymmetry t k (z.2 0 + p.multiplicity • z.2 1)) * collar p t (z.2 1) = _
  rw [← hx, ← hy]
  apply (mul_right_cancel (b := (collar p t y)⁻¹))
  rw [mul_assoc, mul_inv_cancel, mul_one, inv_mul_eq_iff_eq_mul,
    ← mul_assoc, ← SpinGaugeGroup.gauge_conj, adj_collar_real ht]
  congr 1
  rw [add_comm, ← AddCircle.coe_nsmul, ← AddCircle.coe_add,
    axialSymmetry_real hk, axialSymmetry_real hk, axialTransport_add, nsmul_eq_mul, AdjointGaugeGroup.conj_proj]
  group

open scoped LieCharts in
theorem cutConfig_referenceConfiguration {z : Cyl} (hz : z ∈ (tube p).domain) (v : TangentFiber Cyl) :
    (cutConfig (tube p) (framedSpinBundle p t) (referenceConfiguration t)).A z v =
      v.2 0 • ((-(2 * Real.pi)) • TorusAngles.lie t) := by
  let T := tube p
  obtain ⟨Y, hY, eY⟩ := (show SmoothAt 1 (fun w : Cyl => w.2 1) z from smoothAt_snd.apply 1).lift_circle
  let L (w : Cyl) := p.multiplicity * Y w
  have hL : SmoothAt 1 L z := smoothAt_const.mul hY
  have eL (w : Cyl) : (L w : UnitAddCircle) = p.multiplicity • w.2 1 := by
    unfold L
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
    exact congrArg (p.multiplicity • ·) (congrFun eY w).symm
  let u (w : Cyl) := (axialTransport t (L w))⁻¹
  have s : Smooth 1 (axialTransport t) := (smooth_axialTransport t).of_le le_top
  have hu : SmoothWithin 1 u T.domain z := (s.comp_smoothAt hL).ginv.smoothWithin
  have eu : SpinGaugeGroup.adj ∘ (framedSpinBundle p t).frame⁻¹ = AdjointGaugeGroup.proj ∘ u := by
    funext w
    change SpinGaugeGroup.adj ((collar p t (w.2 1))⁻¹) = AdjointGaugeGroup.proj ((axialTransport t (p.multiplicity * Y w))⁻¹)
    have ew : w.2 1 = (Y w : UnitAddCircle) := congrFun eY w
    rw [map_inv, ew, adj_collar_real ht, map_inv]
  have du : Lie.logDerivativeWithin u⁻¹ T.domain z v = Manifolds.diff L z v • ((2 * Real.pi) • TorusAngles.lie t) := by
    rw [show u⁻¹ = axialTransport t ∘ L from funext fun _ => inv_inv _]
    show diffWithin (axialTransport t ∘ L) T.domain z v = _
    rw [diffWithin_eq_diff hz T.uniqueDiffOnLeaves_domain (s.comp_smoothAt hL), diff_comp s.smoothAt hL]
    exact leftD_axialTransport ..
  change (Bundle.actWithin 1 1 (framedSpinBundle p t).frame⁻¹ (Configuration.pullW T.embedding (referenceConfiguration t) T.domain) T.domain).A z v = _
  rw [actW_A_lift hz T.uniqueDiffOnLeaves_domain hu eu, Bundle.one_gaugeWithin, add_apply, du]
  change Lie.Ad GaugeGroup ((axialTransport t (L z))⁻¹)
    ((referenceConfiguration t).A (T z) (diffWithin T.embedding T.domain z v)) + _ = _
  dsimp only [T]
  rw [referenceConfiguration_A, referenceConnection_apply, da (collar_compatible ht).tube hz v hL eL,
    neg_smul, smul_neg, smul_neg, map_neg, ad_fix, add_smul]
  abel

theorem cutX_referenceConfiguration {z : Cyl} (hz : z ∈ (tube p).domain) :
    configurationLocal (tube p) (framedSpinBundle p t) (referenceConfiguration t) z = BoundaryFiber.mk 0 (flatReference t) := by
  rw [configurationLocal, Function.comp_apply]
  refine BoundaryFiber.ext ?_ (TangentialFiber.ext ?_ ?_)
  · rw [pack_normal, BoundaryFiber.normal_mk]
    exact (cutConfig_referenceConfiguration ht hz _).trans (zero_smul ℝ _)
  · intro i
    rw [pack_a, BoundaryFiber.tan_mk]
    exact (cutConfig_referenceConfiguration ht hz _).trans (center_eq t i)
  · rw [pack_v, BoundaryFiber.tan_mk, v_center]
    exact congrFun (cutConfig_referenceConfiguration_v p t) _

theorem trX0_referenceConfiguration :
    configurationPointwiseTrace (tube p) (framedSpinBundle p t) (referenceConfiguration t) = fun _ => flatReference t := by
  funext y
  rw [configurationPointwiseTrace, cutX_referenceConfiguration ht ((tube p).centralSlice_domain _), BoundaryFiber.tan_mk]

theorem pot_omega {z : Cyl} (hz : z ∈ (tube p).domain) (i : Fin 3) :
    ((framedSpinBundle p t).bundle.pull (tube p).embedding).potentialWithin (framedSpinBundle p t).frame
        (Connection.pullWithin (tube p).embedding (tube p).domain ((equation p).conn (referenceConfiguration t).A))
        (tube p).domain z (Hexagonal.col i.succ) =
      SpinGaugeGroup.gauge.dLie ((flatReference t).connection i) := by
  rw [pot_formula (collar_compatible ht) (referenceConfiguration t) hz, Hexagonal.col_succ, cutConfig_referenceConfiguration ht hz,
    SpinGaugeGroup.dLie_gauge]
  exact Prod.ext rfl (center_eq t i)

end Yamabe.TorusCap.DiskBundle

end
end
end OAI
