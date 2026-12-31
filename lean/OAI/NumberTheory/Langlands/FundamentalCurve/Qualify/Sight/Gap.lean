module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Analysis

/-!
# Integrated local diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

open JetLaw _root_.MeasureTheory

variable {R : Arith} [R.NeutralTensor]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {P : PrimePlaces R} {A : R.N}
variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (s : Sight P D) (f : Profile G) (e d a b : Expr D A)

omit [CompactSpace G] in
theorem regular (x : Leaf D A G) : Probe.Regular (s.probe x) := by
  cases x with
  | step g => exact .marks (g.measurable.mul continuous_scale.measurable)
  | fixed X =>
    exact .cuts fun _ => Metric.equicontinuousAt_iff_right.mpr fun _ he =>
      Eventually.of_forall fun _ _ => by simpa using he
  | jet Y h =>
    refine .cuts ?_
    have hc : Continuous (fun z => turn D A (z * s.θ⁻¹) Y) :=
      (continuous_turn s.continuous).comp (continuous_id.mul continuous_const)
    refine fun z => Metric.equicontinuousAt_iff_right.mpr fun ε he => ?_
    filter_upwards [hc.continuousAt (Metric.ball_mem_nhds _ he)] with u hu
    intro n
    rw [h.inv_dist, dist_comm]
    exact hu

theorem integrable :
    Integrable (density s.γ f e s.probe) (kappa G) :=
  (s.control _).integrable_density f e s.regular

omit [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem gapAt_eq :
    s.gapAt f e d = fun z =>
      density s.γ f d s.probe z - density s.γ f (e ⊔ d) s.probe z := by
  funext z
  unfold gapAt density
  rw [← sub_div]
  congr 1
  change gap _ _ = gap ⊤ (s.atDepth (delay f z) z d) -
    gap ⊤ (s.atDepth _ z e ⊔ s.atDepth _ z d)
  simp only [gap_eq, top_sup_eq, delay]; ring

theorem intGap : Integrable (s.gapAt f e d) (kappa G) := by
  rw [gapAt_eq]
  exact (s.integrable f _).sub (s.integrable f _)

theorem g_eq : s.g f e d = s.col f d - s.col f (e ⊔ d) := by
  rw [g, gapAt_eq, integral_sub (s.integrable f _) (s.integrable f _)]
  rfl

theorem g_nonneg : 0 ≤ s.g f e d :=
  integral_nonneg fun z => div_nonneg (gap_nonneg ..) (scale_pos z).le

theorem g_self : s.g f e e = 0 := by simp [g, gapAt]

theorem g_triangle : s.g f e a ≤ s.g f e d + s.g f d a := by
  unfold g
  rw [← integral_add (s.intGap ..) (s.intGap ..)]
  refine integral_mono (s.intGap ..) ((s.intGap ..).add (s.intGap ..)) fun z => ?_
  unfold gapAt
  rw [← add_div]
  exact div_le_div_of_nonneg_right (gap_triangle ..) (scale_pos z).le

theorem g_mod :
    s.g f (e ⊔ d) (a ⊔ b) + s.g f (e ⊓ d) (a ⊓ b) ≤ s.g f e a + s.g f d b := by
  unfold g
  rw [← integral_add (s.intGap ..) (s.intGap ..), ← integral_add (s.intGap ..) (s.intGap ..)]
  refine integral_mono ((s.intGap ..).add (s.intGap ..)) ((s.intGap ..).add (s.intGap ..))
    fun z => ?_
  unfold gapAt
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (gap_sup_add_gap_inf ..) (scale_pos z).le

theorem g_le : s.g f e d ≤ s.d f e d :=
  le_add_of_nonneg_right (s.g_nonneg ..)

theorem d_nonneg : 0 ≤ s.d f e d :=
  le_trans (s.g_nonneg ..) (s.g_le ..)

theorem d_self : s.d f e e = 0 := by simp [Sight.d, g_self]

theorem d_comm : s.d f e d = s.d f d e := add_comm ..

theorem d_triangle : s.d f e a ≤ s.d f e d + s.d f d a := by
  unfold Sight.d
  linarith [s.g_triangle f e d a, s.g_triangle f a d e]

theorem d_mod :
    s.d f (e ⊔ d) (a ⊔ b) + s.d f (e ⊓ d) (a ⊓ b) ≤ s.d f e a + s.d f d b := by
  unfold Sight.d
  linarith [s.g_mod f e d a b, s.g_mod f a b e d]

theorem d_sup : s.d f (e ⊔ d) (a ⊔ b) ≤ s.d f e a + s.d f d b :=
  le_trans (le_add_of_nonneg_right (s.d_nonneg ..)) (s.d_mod ..)

theorem d_inf : s.d f (e ⊓ d) (a ⊓ b) ≤ s.d f e a + s.d f d b :=
  le_trans (le_add_of_nonneg_left (s.d_nonneg ..)) (s.d_mod ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight
