module
public import OAI.Yamabe.TorusCap.DiskBundle.SpinCollarIdentities
public import OAI.Yamabe.TorusCap.DiskBundle.SpinReference
public import OAI.Yamabe.Localization.LiftedHolonomyDef
public import OAI.Yamabe.TorusCap.BoundaryHolonomyLoop
public import OAI.Yamabe.Monopole.Pullback
import OAI.Yamabe.TorusCap.SpinGeometry.SpinAxialIdentities
import OAI.Yamabe.Localization.HolonomyConfiguration
import OAI.Yamabe.Localization.LiftedHolonomy
import OAI.Yamabe.Monopole.TorusExp
import OAI.Yamabe.TorusCap.BoundaryHolonomyLoopIdentities
import OAI.Yamabe.TorusCap.DiskBundle.Space
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Smooth.Operations

/-! Periodic spin correction to holonomy, and reference core holonomies. -/

namespace OAI

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open Yamabe.Manifolds Yamabe.Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Localization.Holonomy

private theorem zexp {p : Slope} {t : TorusAngles}
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
    (i : ℤ) : axialTransport t (p.multiplicity * (i : ℝ)) = GaugeGroup.z ^ i := by
  let f : Multiplicative ℝ →* GaugeGroup :=
    ⟨⟨fun r => axialTransport t r.toAdd, axialTransport_zero t⟩, fun _ _ => axialTransport_add ..⟩
  calc
    _ = f (Multiplicative.ofAdd (i • (p.multiplicity : ℝ))) := by rw [zsmul_eq_mul, mul_comm]; rfl
    _ = (axialTransport t p.multiplicity) ^ i := f.map_zpow _ i
    _ = _ := by rw [axialTransport_natCast, ht]

private theorem ud : UniqueDiffOnLeaves (Set.Icc (0 : ℝ) 1) :=
  uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Icc zero_lt_one)

private theorem hvA (t : TorusAngles) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (referenceConfiguration t).A ((core ∘ CoreTorus.loopA) s) (diffWithin (core ∘ CoreTorus.loopA) (Set.Icc 0 1) s 1) =
      -((2 * Real.pi) • TorusAngles.lie t) := by
  rw [diffWithin_eq_diff hs ud (smooth_core.comp CoreTorus.smooth_loopA).smoothAt,
    diff_comp smooth_core.smoothAt CoreTorus.smooth_loopA.smoothAt, diff_core]
  unfold CoreTorus.loopA
  rw [diff_prodMk smooth_coe_circle.smoothAt smoothAt_const, diff_coe_circle,
    referenceConfiguration_A, referenceConnection_apply]
  exact one_smul ℝ _ |>.trans (neg_smul ..)

private theorem hvB (t : TorusAngles) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (referenceConfiguration t).A ((core ∘ CoreTorus.loopB) s) (diffWithin (core ∘ CoreTorus.loopB) (Set.Icc 0 1) s 1) =
      0 := by
  rw [diffWithin_eq_diff hs ud (smooth_core.comp CoreTorus.smooth_loopB).smoothAt,
    diff_comp smooth_core.smoothAt CoreTorus.smooth_loopB.smoothAt, diff_core]
  unfold CoreTorus.loopB
  rw [diff_prodMk smoothAt_const smooth_coe_circle.smoothAt, diff_const,
    referenceConfiguration_A, referenceConnection_apply]
  exact zero_smul ℝ _

theorem holonomy_collar {p : Slope} {t : TorusAngles}
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
    {c : Configuration Tor3} (hc : (1 : Bundle Tor3 SpinGaugeGroup).SmoothConfig 0 c)
    (o : Tor3) :
    ∃ k : GaugeGroup, ∀ v : Fin 3 → ℤ,
    holonomy (Bundle.act 1 1 (fun y : Tor3 => (collar p t (y 1))⁻¹) c).A (yLoop v o) =
      GaugeGroup.z ^ v 1 * (k * holonomy c.A (yLoop v o) * k⁻¹) := by
  let r := circleLog (o 1)
  let k := (axialTransport t (p.multiplicity * r))⁻¹
  refine ⟨k, fun v => ?_⟩
  let u : Tor3 → SpinGaugeGroup := fun y => (collar p t (y 1))⁻¹
  have su : Smooth 1 u :=
    (((smooth_collar ht).of_le le_top).comp (smooth_apply _)).ginv
  let l (s : ℝ) := r + s * (v 1 : ℝ)
  have el (s : ℝ) : yLoop v o s 1 = (l s : UnitAddCircle) := by
    dsimp only [l, r]
    rw [yLoop_apply, AddCircle.coe_add, coe_circleLog]
  let g (s : ℝ) := (axialTransport t (p.multiplicity * l s))⁻¹
  have sl : Smooth ⊤ l := smooth_const.add (smooth_id.mul smooth_const)
  have cg : Continuous g :=
    ((smooth_axialTransport t).comp (smooth_const.mul sl)).ginv.continuous
  have pg (s : ℝ) : AdjointGaugeGroup.proj (g s) = SpinGaugeGroup.adj (u (yLoop v o s)) := by
    dsimp only [g, u]
    rw [map_inv, map_inv, el, adj_collar_real ht]
  have g0 : g 0 = k := by simp [g,l,k]
  have g1 : g 1 = GaugeGroup.z ^ v 1 * k := by
    dsimp only [g, l, k]
    rw [one_mul, mul_add, axialTransport_add, zexp ht, mul_inv_rev, ← inv_zpow, GaugeGroup.inv_z]
  rw [holonomy_act hc (smooth_yLoop v o).smoothOn su cg.continuousOn (fun s _ => pg s),
    g0, g1, mul_assoc, mul_assoc, mul_assoc]

theorem holonomy_referenceConfiguration_loopA (t : TorusAngles) :
    holonomy (referenceConfiguration t).A (core ∘ CoreTorus.loopA) = DiagonalTorus.gauge t.diag := by
  rw [holonomy_const _ (hvA t), neg_neg, TorusAngles.exp_lie]

theorem holonomy_referenceConfiguration_loopB (t : TorusAngles) :
    holonomy (referenceConfiguration t).A (core ∘ CoreTorus.loopB) = 1 := by
  rw [holonomy_const _ (hvB t), neg_zero, Lie.exp_zero]

theorem liftHolonomy_referenceConfiguration_loopA (t : TorusAngles) :
    liftedHolonomy (referenceConfiguration t).A (core ∘ CoreTorus.loopA) =
      Lie.exp UniversalGaugeCover ((2 * Real.pi) • TorusAngles.lie t) := by
  rw [liftedHolonomy_const _ (hvA t), neg_neg]

theorem liftHolonomy_referenceConfiguration_loopB (t : TorusAngles) :
    liftedHolonomy (referenceConfiguration t).A (core ∘ CoreTorus.loopB) = 1 := by
  rw [liftedHolonomy_const _ (hvB t), neg_zero, Lie.exp_zero]

end Yamabe.TorusCap.DiskBundle

end
end
end OAI
