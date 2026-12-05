module

public import OAI.Yamabe.TorusCap.Boundary.GaugeOn
public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
import OAI.Yamabe.Manifolds.Lie.LogDerivative
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Monopole.Pullback
import OAI.Yamabe.Gauge.MatrixEstimates

namespace OAI

open scoped Yamabe.Manifolds.LieCharts

/-! Restriction of gauge action to tangential data on each slice of a cylinder. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Manifolds Monopole
open scoped Yamabe.NormedInstances

variable {k : Cyl → SpinGaugeGroup} {D : Set Cyl}
  (hD : UniqueDiffOnLeaves D) (hk : SmoothOn 1 k D) (hr : ∀ z ∈ D, SpinGaugeGroup.rot (k z) = 1)
  (c : Configuration Cyl)
include hD hk hr

lemma tan_pack_actW {s : ℝ} (hs : ∀ y : Tor3, (s, y) ∈ D) (y : Tor3) :
    (pack ((1 : Bundle Cyl SpinGaugeGroup).actWithin 1 k c D (s, y))).tan =
    onGauge (fun z => SpinGaugeGroup.vert (k (s, z)))
      (fun z => (pack (c (s, z))).tan) y := by
  apply TangentialFiber.ext
  · intro i
    rw [onGauge_a, pack_a, pack_a]
    refine (Gauge.actW_A_trivial hD (hs y) hk hr c (0, Hexagonal.e i)).trans ?_
    congr 1
    -- Slice restriction for the left derivative
    let f := fun z => (SpinGaugeGroup.vert (k z))⁻¹
    have hf : SmoothWithin 1 f D (s, y) :=
      ((SpinGaugeGroup.smooth_vert.of_le le_top).comp_smoothWithin (hk _ (hs y))).ginv
    symm
    change diffWithin (f ∘ Prod.mk s) Set.univ y (Hexagonal.e i) = _
    rw [diffWithin_comp (f := Prod.mk s) (Set.mem_univ y) uniqueDiffOnLeaves_univ hf
          (smoothWithin_const.prodMk smoothWithin_id) (fun z _ => hs z),
        diffWithin_inr (Set.mem_univ y) uniqueDiffOnLeaves_univ]
    rfl
  · rw [onGauge_v, pack_v, pack_v, ← SpinGaugeGroup.pos_of_rot_eq_one (hr _ (hs y))]
    rfl

lemma n_pack_actW {z : Cyl} (hz : z ∈ D) :
    (pack ((1 : Bundle Cyl SpinGaugeGroup).actWithin 1 k c D z)).normal =
    Lie.Ad GaugeGroup (SpinGaugeGroup.vert (k z)) (pack (c z)).normal +
    Lie.logDerivativeWithin (fun w => (SpinGaugeGroup.vert (k w))⁻¹) D z (1, 0) := by
  rw [pack_normal, pack_normal]
  exact Gauge.actW_A_trivial hD hz hk hr c (1, 0)

end Yamabe.TorusCap.Boundary.Collar

end
end
end OAI
