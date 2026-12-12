module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Gluing.GeodesicFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Gluing.AnnularEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspParameter


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal UpperHalfPlane Real

universe u

open Function.Periodic
open UpperHalfPlane (ofComplex ofComplex_apply)
open scoped MatrixGroups

variable {R : LevelThreeModel} {r : Roof R.p} (s : LevelThreeCuspData R r)
  {H M : ℝ}

/-- Band corresponding to an interval of clock times. -/
private def logR (i : s.I) (H t : ℝ) : ℝ := -2 * π * (H+t) / s.w i

private def shell (i : s.I) (H c e : ℝ) :=
  ringSet (logR s i H e) (logR s i H c)

variable {a b c e : ℝ}

private lemma shell_mem (i : s.I) {z : ℂ} :
    z ∈ shell s i H c e ↔ z ≠ 0 ∧ altitude s i z - H ∈ Ioo c e := by
  by_cases hz : z = 0
  · exact iff_of_false (fun h ↦ ringNe h hz) (fun h ↦ h.1 hz)
  change (cuspRadius (s.w i) (H+e) < ‖z‖ ∧ ‖z‖ < cuspRadius (s.w i) (H+c)) ↔ _
  have ha := cuspRadius_strictAnti (s.pos i)
  rw [← altitude_radius s i hz, ha.lt_iff_gt, ha.lt_iff_gt,
    and_iff_right hz, mem_Ioo, lt_sub_iff_add_lt', sub_lt_iff_lt_add', and_comm]

private lemma shell_disc (i : s.I) (hc : 0 ≤ c) :
    shell s i H c e ⊆ disc s i H := by
  intro z hz
  obtain ⟨hn, h, -⟩ := (shell_mem s i).mp hz
  exact (altitude_iff s i hn).mpr (sub_pos.mp (hc.trans_lt h))

namespace ControlledGateLaws

variable {s} {D : Type} {X : Type u} [MetricSpace X]
  (g : ControlledGateLaws s H a b D X) (d : D)

def price (i : s.I) : ℝ :=
  (s.w i : ℝ) * a * g.v i d ^ 2 / 2 + (s.w i : ℝ) * (b-a) * g.u i d ^ 2 / 2

lemma price_nonneg (i : s.I) : 0 ≤ g.price d i := by
  unfold price
  have := g.a0
  have := sub_nonneg.mpr g.ab
  positivity

variable [Triad]

section
variable [MeasurableSpace r.cap.X] [BorelSpace r.cap.X]
  {B : Form X} (bL : B.Local) (bB : MeshCosts.Bills B)

include bL bB

private lemma shell_mass (i : s.I) (hc : 0 ≤ c) (he : e ≤ b)
    {speed} (leg : Leg (g.path i d) c e speed) :
    B.bill id (g.field d) (s.c i '' shell s i H c e) =
      ENNReal.ofReal ((s.w i : ℝ) * (e-c) * speed^2 / 2) := by
  have hw := s.pos i
  have hd (z) (hz : z ∈ shell s i H c e) :
      g.field d (s.c i z) = g.path i d (altitude s i z - H) := by
    obtain ⟨hn, -, up⟩ := (shell_mem s i).mp hz
    rw [g.reach _ _ (shell_disc s i hc hz), tick, ite_eq_right hn, min_eq_left (up.le.trans he)]
  have lo : logR s i H e ≤ logR s i H c := Real.exp_le_exp.mp
    ((cuspRadius_strictAnti hw).antitone (by gcongr; exact leg.le))
  refine (ring_mass bL bB (g.even.lip d) (s.c i) lo
    ((shell_disc s i hc).trans (disc_source s g.high i))
    (speed * (-(s.w i : ℝ)/(2*π))) ?_).trans ?_
  · intro z hz w hw'
    rw [hd z hz, hd w hw',
      leg.uniform _ (Ioo_subset_Icc_self ((shell_mem s i).mp hz).2)
        _ (Ioo_subset_Icc_self ((shell_mem s i).mp hw').2),
      altitude_log, altitude_log, sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
      abs_mul speed, abs_of_nonneg leg.nonneg, mul_assoc]
  · congr 1
    unfold logR
    field_simp
    ring

private lemma hood_pair (i : s.I) :
    B.bill id (g.field d) (hood s i H) = ENNReal.ofReal
      (((s.w i : ℝ) * a * g.v i d ^ 2 / 2) +
        ((s.w i : ℝ) * (b-a) * g.u i d ^ 2 / 2)) := by
  let ν := B.bill id (g.field d)
  let P := s.c i '' shell s i H 0 a
  let Q := s.c i '' shell s i H a b
  have sp := shell_disc s (H := H) (e := a) i le_rfl
  have sq := shell_disc s (H := H) (e := b) i g.a0
  have ds := disc_source s g.high i
  have dj : Disjoint P Q := by
    rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    cases (s.c i).injOn (ds (sq hw)) (ds (sp hz)) e
    exact lt_asymm ((shell_mem s i).mp hz).2.2 ((shell_mem s i).mp hw).2.1
  have mq : MeasurableSet Q :=
    ((s.c i).isOpen_image_of_subset_source ringOpen (sq.trans ds)).measurableSet
  have ae (t) : ∀ᵐ x ∂ν, g.field d x ≠ g.path i d t :=
    ae_iff.mpr (by simpa using level_null (g.even.lip d) bB (g.path i d t))
  have agree : hood s i H =ᵐ[ν] (P ∪ Q : Set _) := by
    filter_upwards [ae a, ae b] with x ha hb
    apply propext
    have sub : P ∪ Q ⊆ hood s i H := union_subset (image_mono sp) (image_mono sq)
    refine ⟨?_, fun h ↦ sub h⟩
    rintro ⟨z,hz,rfl⟩
    rw [g.reach _ _ hz, tick] at ha hb
    by_cases hn : z = 0
    · exact (hb (by rw [ite_eq_left hn])).elim
    have lt : altitude s i z - H < b := by
      by_contra! ge
      exact hb (by rw [ite_eq_right hn, min_eq_right ge])
    rw [ite_eq_right hn, min_eq_left lt.le] at ha
    have ht := sub_pos.mpr ((altitude_iff s i hn).mp hz)
    rcases lt_trichotomy (altitude s i z - H) a with h|e|h
    · exact Or.inl ⟨z, (shell_mem s i).mpr ⟨hn,ht,h⟩, rfl⟩
    · exact (ha (congrArg _ e)).elim
    · exact Or.inr ⟨z, (shell_mem s i).mpr ⟨hn,h,lt⟩, rfl⟩
  refine (measure_congr agree).trans ?_
  rw [measure_union dj mq]
  unfold ν P Q
  rw [g.shell_mass d bL bB i le_rfl g.ab (g.first i d),
    g.shell_mass d bL bB i g.a0 le_rfl (g.last i d), sub_zero, ENNReal.ofReal_add]
  · have := g.a0
    positivity
  · have := sub_nonneg.mpr g.ab
    positivity

theorem billed : B.bill id (g.field d) univ = ENNReal.ofReal (∑ i, g.price d i) := by
  have ae : univ =ᵐ[B.bill id (g.field d)] ⋃ i, hood s i H := by
    have ha : ∀ᵐ x ∂B.bill id (g.field d), g.field d x ≠ g.root d :=
      ae_iff.mpr (by simpa using level_null (g.even.lip d) bB (g.root d))
    filter_upwards [ha] with x hx
    exact propext (iff_of_true trivial
      (mem_iUnion.mpr (on_hood s g.high (fun h ↦ hx (g.core d h)))))
  have dj : Pairwise (Function.onFun Disjoint (fun i ↦ hood s i H)) :=
    fun _ _ n ↦ disjoint_left.mpr (fun _ h k ↦ n (hood_unique s g.high h k))
  rw [measure_congr ae, measure_iUnion dj (fun i ↦ (hood_open s g.high i).measurableSet),
    tsum_fintype, ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl (fun i _ ↦ g.hood_pair d bL bB i)
  · exact fun i _ ↦ g.price_nonneg d i

end

variable [WSpace X] [Space X] [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
  [MeshCosts.Wash.{u}] [MeshCosts.Tablet.{u}]

lemma costed : SurfaceEnergy.cost (g.field d) = ENNReal.ofReal (∑ i, g.price d i) := by
  borelize r.cap.X
  obtain ⟨B,hB⟩ := (MeshCosts.Tablet.wax X).get
  rw [← hB.closed (g.field d) (g.even.lip d)]
  exact g.billed d hB.toLocal (MeshCosts.Wash.bills hB.toLocal)

end ControlledGateLaws

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing
