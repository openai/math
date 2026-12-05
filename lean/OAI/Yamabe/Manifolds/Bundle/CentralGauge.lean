module
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Monopole.PointwiseStabilizers
import OAI.Yamabe.Manifolds.ChartCalculus

namespace OAI

/-!
# Action of central gauges on configurations
-/

public section
noncomputable section
namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole
open scoped Yamabe.NormedInstances LieCharts

variable {X : Type} [TopologicalSpace X] [Space X] (B : Bundle X SpinGaugeGroup)

private theorem conj_eq_of_commute {G : Type} [Group G] {g h : G} (c : Commute g h) :
    g⁻¹ * h * g = h := by
  rw [mul_assoc, ← c.eq, inv_mul_cancel_left]

theorem smoothBundleMap_iff_of_commute {n : ℕ∞} {k : X → SpinGaugeGroup}
    (hk : ∀ x a, Commute a (k x)) :
    B.SmoothBundleMap B n k ↔ Smooth n k := by
  unfold SmoothBundleMap SmoothBundleMapAt SmoothBundleMapWithin
  simp_rw [conj_eq_of_commute (hk _ _)]
  rfl

theorem smoothBundleMap_circle (z : Circle) : B.SmoothBundleMap B ⊤
    (fun _ => SpinGaugeGroup.gauge (GaugeGroup.circle z)) := by
  rw [smoothBundleMap_iff_of_commute B (fun _ a => SpinGaugeGroup.commute_circle a z)]
  exact smooth_const

theorem smoothBundleMap_triFlip : B.SmoothBundleMap B ⊤
    (fun _ => SpinGaugeGroup.gauge GaugeGroup.triFlip) := by
  rw [smoothBundleMap_iff_of_commute B (fun _ a => SpinGaugeGroup.commute_triFlip a)]
  exact smooth_const

variable {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : Configuration X)

theorem act_A_of_commute {k : X → SpinGaugeGroup} (hk : ∀ x a, Commute a (k x))
    (x : X) :
    (B.act B k c).A x = c.A x + Lie.logDerivative (SpinGaugeGroup.adj ∘ k)⁻¹ x := by
  let b := SpinGaugeGroup.adj ∘ k
  have e : (B.adjointGaugeBundle.frame x)⁻¹ * b⁻¹ * B.adjointGaugeBundle.frame x = b⁻¹ := by
    funext y
    exact conj_eq_of_commute (((hk y (B.frame x y)).map SpinGaugeGroup.adj).inv_right)
  have ec : SmoothGroupHom.conj (b x) = SmoothGroupHom.id AdjointGaugeGroup := by
    refine SmoothGroupHom.ext fun a => ?_
    rw [SmoothGroupHom.conj_apply, SmoothGroupHom.id_apply]
    have comm : Commute a (b x) := by
      obtain ⟨g, rfl⟩ := AdjointGaugeGroup.proj_surjective a
      rw [← SpinGaugeGroup.adj_gauge]
      exact (hk x _).map SpinGaugeGroup.adj
    rw [← comm.eq, mul_inv_cancel_right]
  change (Lie.Ad AdjointGaugeGroup (b x)).toContinuousLinearMap ∘L c.A x +
    Lie.logDerivative ((B.adjointGaugeBundle.frame x)⁻¹ * b⁻¹ * B.adjointGaugeBundle.frame x) x = _
  rw [e, ← SmoothGroupHom.dLie_conj, ec, SmoothGroupHom.dLie_id]
  rfl

private theorem act_A_const {g : GaugeGroup} (hc : ∀ a, Commute a (SpinGaugeGroup.gauge g)) :
    (B.act B (fun _ => SpinGaugeGroup.gauge g) c).A = c.A := by
  funext x
  rw [act_A_of_commute B c (fun _ => hc)]
  change c.A x + diff (fun _ => (SpinGaugeGroup.adj (SpinGaugeGroup.gauge g))⁻¹) x = _
  rw [diff_const, add_zero]

theorem act_A_circle (z : Circle) :
    (B.act B (fun _ => SpinGaugeGroup.gauge (GaugeGroup.circle z)) c).A = c.A :=
  act_A_const B c (fun _ => SpinGaugeGroup.commute_circle _ _)

theorem act_A_triFlip :
    (B.act B (fun _ => SpinGaugeGroup.gauge GaugeGroup.triFlip) c).A = c.A :=
  act_A_const B c SpinGaugeGroup.commute_triFlip

theorem act_circle_fixed (z : Circle) (h : ∀ x, Spinor.charged (c.v x) = 0) :
    B.act B (fun _ => SpinGaugeGroup.gauge (GaugeGroup.circle z)) c = c :=
  Configuration.ext (act_A_circle B c z) (funext fun x => SpinGaugeGroup.pos_circle_fixed z (h x))

theorem act_circle_fixed_iff {z : Circle} (hz : z ≠ 1) :
    B.act B (fun _ => SpinGaugeGroup.gauge (GaugeGroup.circle z)) c = c ↔ ∀ x, Spinor.charged (c.v x) = 0 :=
  ⟨fun h x => (SpinGaugeGroup.pos_circle_fixed_iff hz _).mp (congrFun (congrArg Configuration.v h) x),
    act_circle_fixed B c z⟩

theorem act_triFlip_fixed_iff :
    B.act B (fun _ => SpinGaugeGroup.gauge GaugeGroup.triFlip) c = c ↔ ∀ x, Spinor.tri (c.v x) = 0 :=
  ⟨fun h x => (SpinGaugeGroup.pos_triFlip_fixed_iff _).mp (congrFun (congrArg Configuration.v h) x),
    fun h => Configuration.ext (act_A_triFlip B c) (funext fun x =>
      (SpinGaugeGroup.pos_triFlip_fixed_iff _).mpr (h x))⟩

end Yamabe.Manifolds.Bundle

end

end

end OAI
