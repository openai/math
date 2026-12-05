module
public import OAI.Yamabe.Localization.SmallEnergyBounds
public import OAI.Yamabe.Localization.EnergyDensity
public import OAI.Yamabe.Localization.GeometricBounds
import OAI.Yamabe.Localization.LimitDensity
import OAI.Yamabe.Localization.EnergyConvergence
import OAI.Yamabe.Localization.LimitVolume
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Localization.CutoffProperties

namespace OAI

/-!
Localized energy estimates imply small energy on the surgery region.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.Localization.Seam

open Frontier
open Filter Topology Set MeasureTheory Manifolds Monopole
open scoped Yamabe.NormedInstances

venues X E
variable [CompactSpace X]

theorem smallEnergyOn_of_energyBounds
    {o : Orientation X} {b : HybridGeometry X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
    (base : b.Regular o) (bundle : B.Regular ⊤) (eqn : q.RegularBackground B.rotationBundle) (cfg : B.SmoothConfig ⊤ z)
    {L ε : ℝ} (h : Energy.EnergyBounds b q B z L ε)
    {s : Set X} (clean : ∀ x ∈ s, b.σ x = 0) :
    SmallEnergyOn q B z L ε s := by
  have := (vol_props eqn (bundle.push SpinGaugeGroup.rot)).1
  have cw : Continuous (fun x => 1 - b.energyCutoff x) := continuous_const.sub base.energyCutoff.continuous
  refine DensityComponent.smallEnergy_of_bound (fun x _ => h.spin x) ?_
  intro a K hK hs
  have cd := a.continuous_den bundle eqn cfg
  have weighted
      (hw : (∫ x, (1 - b.energyCutoff x) * a.den q B z x ∂q.metric.volumeMeasure) ≤ ε) :
      (∫ x in K, a.den q B z x ∂q.metric.volumeMeasure) ≤ ε := by
    refine density_restrict hw hK (cw.mul cd)
      (fun x => mul_nonneg (sub_nonneg.mpr (b.energyCutoff_le_one x)) (a.nonneg q B z x)) ?_
    intro x hx
    beta_reduce
    rw [HybridGeometry.energyCutoff_zero (show b.σ x ≤ 0.6 by rw [clean x (hs hx)]; norm_num), sub_zero, one_mul]
  cases a
  · exact weighted h.spin_int
  · exact weighted h.sd_int
  · exact density_restrict (f := DensityComponent.asd.den q B z) h.asd hK cd
      (DensityComponent.asd.nonneg q B z) (eqOn_refl _ _)

end Yamabe.Localization.Seam

end
end OAI
