module

public import OAI.Yamabe.Surgery.ArcTorus.TwistReplacementData
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.AtlasLocalCharts

namespace OAI

/-! The meridian twist is a local diffeomorphism off the axis and defines a torus surgery. -/

set_option autoImplicit false

namespace Yamabe.Surgery.ArcTorus.MeridianTwist

open Filter Set Topology Yamabe.Manifolds

variable {z : Coord} {w : ℝ}

private theorem shift_smoothAt {a : ℝ → ℝ → UnitAddCircle}
    (ha : SmoothAt ⊤ (Function.uncurry a) (z.1.1, z.2.1)) :
    SmoothAt ⊤ (shift a) z :=
  let h := (smoothAt_id : SmoothAt ⊤ id z)
  let h' := ha.comp_of_eq (h.fst.fst.prodMk h.snd.fst) rfl
  (h.fst.fst.prodMk (h.fst.snd.add_circle h')).prodMk h.snd

private theorem shift_localDiffeomorphismAt {a : ℝ → ℝ → UnitAddCircle}
    (ha : SmoothAt ⊤ (Function.uncurry a) (z.1.1, z.2.1)) :
    LocalDiffeomorphismAt ⊤ (shift a) z :=
  ⟨shift (-a), shift_smoothAt ha, shift_smoothAt ha.neg_circle,
    Eventually.of_forall (shift_leftInverse a), Eventually.of_forall (shift_rightInverse a)⟩

private noncomputable def turnAngle (w : ℝ) (x : ℝ × ℝ) : UnitAddCircle := wind w x.1 x.2

private theorem angle_smoothAt (hw : 0 < w) {x : ℝ × ℝ} (hx : ¬ (x.1 = 0 ∧ x.2 = 0)) :
    SmoothAt ⊤ (turnAngle w) x := by
  rcases lt_or_ge x.2 0 with hu | hu
  · apply (smoothAt_const (y := (0 : UnitAddCircle))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hu)] with y hy
    exact wind_zero hw (.inl (hy.le.trans (abs_nonneg _)))
  · apply smooth_coe_circle.smoothAt.comp
    apply SmoothAt.of_contDiffOn (wind_smooth hw)
    have hopen : IsOpen {x : ℝ × ℝ | x.1 ≠ 0 ∨ 0 < x.2} :=
      (isOpen_ne_fun continuous_fst continuous_const).union
        (isOpen_lt continuous_const continuous_snd)
    apply hopen.mem_nhds
    rcases hu.eq_or_lt with h|h
    · exact .inl fun h' => hx ⟨h', h.symm⟩
    · exact .inr h

private theorem twist_localDiffeomorphismAt (hw : 0 < w) (hz : z ∉ axis) :
    LocalDiffeomorphismAt ⊤ (twist w) z :=
  shift_localDiffeomorphismAt (angle_smoothAt hw hz)

public theorem jump_localDiffeomorphismAt_above (w : ℝ) {v : ℝ} (hz : v < z.2.1) :
    LocalDiffeomorphismAt ⊤ (jump w v) z := by
  apply LocalDiffeomorphismAt.congr _ (jump_above w hz)
  apply shift_localDiffeomorphismAt
  exact smooth_coe_circle.smoothAt.comp ((smooth_iff.mpr (smooth_gain w)).smoothAt.comp smoothAt_id.fst)

end Yamabe.Surgery.ArcTorus.MeridianTwist

namespace Yamabe.Surgery.ArcTorus

open MeridianTwist Yamabe.Manifolds Set

public theorem replacement_good {X : Type} [TopologicalSpace X] [Space X]
    {w : ℝ} {e : Coord → X} (hw : 0 < w)
    (he : InjOn e (tubeDomain w))
    (hla : ∀ z ∈ tubeDomain w, LocalDiffeomorphismAt ⊤ e z) :
    (replacement w e).SurgeryConditions where
  zone_open := tubeDomain_open _
  axis_compact := axis_compact
  axis_sub := axis_subset_tubeDomain hw
  tube_injective := he
  tube_localDiffeomorphismAt := hla
  twist_bij := twist_bij _
  twist_axis := shift_bijOn _ fun p u => p = 0 ∧ u = 0
  twist_localDiffeomorphismAt := fun _ hz => twist_localDiffeomorphismAt hw hz.2
  stable := by
    refine ⟨closedTubeDomain (w / 2), closedTubeDomain_subset (by linarith), closedTubeDomain_compact _, ?_, ?_⟩
    · exact (axis_subset_tubeDomain (half_pos hw)).trans
        (interior_maximal (tubeDomain_subset_closedTubeDomain _) (tubeDomain_open _))
    · exact shift_bijOn _ fun p u => |p| ≤ w / 2 ∧ |u| ≤ w / 2

end Yamabe.Surgery.ArcTorus

end OAI
