module
public import OAI.Yamabe.TorusCap.DiskBundle.SpinReference
public import OAI.Yamabe.TorusCap.DiskBundle.SpinSymmetry
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.Monopole.Pullback
import OAI.Yamabe.TorusCap.DiskBundle.SpinVertical
import OAI.Yamabe.TorusCap.SpinGeometry.SpinAxialIdentities
import OAI.Yamabe.TorusCap.DiskBundle.Space
import OAI.Yamabe.Manifolds.TorusFlat
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Lie.Model

namespace OAI

/-! Flat reference configuration and its symmetry. -/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open SpinBundle
open Yamabe.Manifolds Yamabe.Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

private def circleAngleConnection (t : TorusAngles) : Connection UnitAddCircle AdjointGaugeGroup :=
  fun _ => (ContinuousLinearMap.id ℝ ℝ).smulRight ((-(2 * Real.pi)) • TorusAngles.lie t)

private theorem referenceConfiguration_pull (t : TorusAngles) :
    (referenceConfiguration t).A = Connection.pull firstAngle (circleAngleConnection t) := by
  funext x
  refine ContinuousLinearMap.ext fun v => ?_
  rw [Connection.pull, Connection.pullWithin, ContinuousLinearMap.comp_apply,
      ← Manifolds.diff, diff_a, referenceConfiguration_A, referenceConnection_apply]
  rfl

private theorem smoothConnectionWithin_circleAngleConnection (t : TorusAngles) (x : UnitAddCircle) :
    (1 : Bundle UnitAddCircle AdjointGaugeGroup).SmoothConnectionWithin ⊤ (circleAngleConnection t) Set.univ x := by
  rw [Bundle.smoothConnectionWithin_one_iff, tangentBundle_circle]
  change SmoothWithin ⊤ (circleAngleConnection t) Set.univ x
  unfold circleAngleConnection
  exact smoothWithin_const

private theorem alt_circle (F : Alternating ℝ GaugeAlgebra 2) : F = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h : F (fun _ => 1) = 0 := F.map_eq_zero_of_eq _ rfl (by decide : (0 : Fin 2) ≠ 1)
  calc
    _ = F (fun i => v i • (1 : ℝ)) := by simp
    _ = (∏ i, v i) • F (fun _ => 1) := F.toMultilinearMap.map_smul_univ ..
    _ = 0 := by rw [h, smul_zero]

private theorem sym_apply (t : TorusAngles) (k : GaugeGroup) (x : DiskBundle) :
    sym t k x = SpinGaugeGroup.gauge (axialSymmetry t k (firstAngle x)) :=
  rfl

theorem xSm_referenceConfiguration (t : TorusAngles) :
    (1 : Bundle DiskBundle SpinGaugeGroup).SmoothConfig ⊤ (referenceConfiguration t) := by
  apply Bundle.SmoothConfig.mk _ (by rw [referenceConfiguration_v]; exact Bundle.smoothSection_zero)
  rw [nadj, referenceConfiguration_pull]
  intro x
  have sa : Smooth ⊤ firstAngle := smooth_snd.fst
  exact (smoothConnectionWithin_circleAngleConnection t (firstAngle x)).pullWithin (Set.mem_univ x) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ
    sa.smoothWithin (Set.mapsTo_univ ..) Bundle.regularWithin_one

theorem curvature_referenceConfiguration (t : TorusAngles) :
    (1 : Bundle DiskBundle SpinGaugeGroup).adjointGaugeBundle.curvature (referenceConfiguration t).A = 0 := by
  rw [nadj, referenceConfiguration_pull]
  funext x
  have sa : Smooth 2 firstAngle := smooth_snd.fst
  have cw := (smoothConnectionWithin_circleAngleConnection t (firstAngle x)).of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)
  refine (Bundle.curvatureWithin_pullWithin (Set.mem_univ x) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ sa.smoothWithin
    (Set.mapsTo_univ ..) Bundle.regularWithin_one cw).trans ?_
  rw [pullFormWithin, alt_circle ((1 : Bundle UnitAddCircle AdjointGaugeGroup).curvatureWithin (circleAngleConnection t) Set.univ (firstAngle x))]
  rfl

theorem sym_one (t : TorusAngles) : sym t 1 = 1 := by
  funext x
  rw [sym_apply, axialSymmetry_one, map_one, Pi.one_apply]

theorem sym_mul (t : TorusAngles) (k l : GaugeGroup) :
    sym t (k*l) = sym t k * sym t l := by
  funext x
  simp only [Pi.mul_apply, sym_apply, axialSymmetry_mul, map_mul]

theorem rot_sym (t : TorusAngles) (k : GaugeGroup) (x : DiskBundle) :
    SpinGaugeGroup.rot (sym t k x) = 1 := by
  rw [sym_apply, SpinGaugeGroup.rot_gauge]

theorem smoothOn_sym (t : TorusAngles) :
    SmoothOn ⊤ (fun x : GaugeGroup × DiskBundle => sym t x.1 x.2)
      {x | Commute (DiagonalTorus.gauge t.diag) x.1} := by
  let f (z : GaugeGroup × DiskBundle) := (z.1, firstAngle z.2)
  have mp : Smooth ⊤ f := smooth_fst.prodMk (smooth_a.comp smooth_snd)
  have hm : Set.MapsTo f {x | Commute (DiagonalTorus.gauge t.diag) x.1} {x | Commute (DiagonalTorus.gauge t.diag) x.1} :=
    fun _ h => h
  have so := (smoothOn_axialSymmetry t).comp mp.smoothOn hm
  exact SpinGaugeGroup.gauge.smooth.comp_smoothOn so

open scoped LieCharts in
theorem act_sym_referenceConfiguration {t : TorusAngles} {k : GaugeGroup}
    (hk : Commute (DiagonalTorus.gauge t.diag) k) :
    Bundle.act 1 1 (sym t k) (referenceConfiguration t) = referenceConfiguration t := by
  let g := axialSymmetry t k
  have sg : Smooth 1 g := (smooth_axialSymmetry hk).of_le le_top
  have sa : Smooth 1 firstAngle := smooth_snd.fst
  change Bundle.act 1 1 (SpinGaugeGroup.gauge ∘ (g ∘ firstAngle)) _ = _
  refine act_vertical (sg.comp sa) ?_ (referenceConfiguration_v _) (referenceConfiguration_v _)
  funext x
  rw [Bundle.gauge, Bundle.one_gaugeWithin]
  refine ContinuousLinearMap.ext fun v => ?_
  have du : Lie.logDerivativeWithin (g ∘ firstAngle)⁻¹ Set.univ x v = Lie.logDerivative g⁻¹ (firstAngle x) v.2.1 := by
    show Manifolds.diff ((fun y => (g y)⁻¹) ∘ firstAngle) x v = _
    rw [diff_comp sg.ginv.smoothAt sa.smoothAt, ContinuousLinearMap.comp_apply, diff_a]
    rfl
  rw [add_apply, du]
  change Lie.Ad GaugeGroup (g (firstAngle x)) ((referenceConfiguration t).A x v) +
      Lie.logDerivative (fun y => (axialSymmetry t k y)⁻¹) (firstAngle x) v.2.1 = _
  dsimp [g]
  rw [leftD_axialSymmetry_inv hk, referenceConfiguration_A, referenceConnection_apply, neg_smul, smul_neg, map_neg]
  dsimp
  abel

end Yamabe.TorusCap.DiskBundle

end
end
end OAI
