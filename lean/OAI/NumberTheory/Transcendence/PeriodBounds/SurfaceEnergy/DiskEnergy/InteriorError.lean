module

import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatClipping
import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatBoundaryError
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.InteriorEstimates

/-!
# Interior error from small cost

Via DiskData.clipped and WeakCalculus.CapacityEstimate (as in WeakCalculus.Band.pitch_le).
Now the circle comparison for high error uses boundary on either side,
so covers the through-the-rim hedge too.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u v
local notation "D" => closedBall (0 : ℂ) 1
local notation "A" => ball (0 : ℂ) 1

open FieldRecovery

namespace DiskData

variable {X : Type v} [MetricSpace X] [WSpace X] [Space X] [DiskSpace X]
  {B : Form X} {b : ℝ} {f : ℂ → X} {u : C(Circle, X)} {M : ℝ}

private theorem reach (hp : DiskData B b f u M) {z : ℂ} {ρ : ℝ}
    (hz : z ∈ D) (high : 0 < dist (f z) (CAT.fill u z) - b*M*ρ)
    (t : ℝ) (ht : t ∈ Ioo 0 ρ) :
    ∃ w ∈ sphere z t, w ∈ A ∧
      dist (f z) (CAT.fill u z) - b*M*ρ ≤ dist (f w) (CAT.fill u w) := by
  let s := closedBall z t ∩ D
  have hs : IsCompact s := (isCompact_closedBall ..).inter (isCompact_closedBall ..)
  have hD : s ⊆ D := inter_subset_right
  have c : z ∈ s := ⟨mem_closedBall_self ht.1.le, hz⟩
  -- As in PeriodRelations Disk.Max dsh_max.
  have p := (WHolo.const (f z) _).psh_dist ((wholo_fill u).mono hD)
  have cp := hs.of_isClosed_subset isClosed_frontier hs.isClosed.frontier_subset
  obtain ⟨w,hw,max⟩ := cp.exists_isMaxOn
    (nonempty_frontier_iff.mpr ⟨⟨z,c⟩, hs.ne_univ⟩)
    (p.continuousOn.mono hs.isClosed.frontier_subset)
  obtain ⟨near,inD⟩ := hs.isClosed.frontier_subset hw
  have big : dist (f z) (CAT.fill u z) - b*M*ρ ≤ dist (f w) (CAT.fill u w) := by
    refine (sub_le_iff_le_add').mpr
      ((p.le_const hs (fun _ ha => max ha) z c).trans
        ((dist_triangle _ (f w) _).trans (add_le_add ?_ le_rfl)))
    refine (hp.lip_disk.dist_le_mul z hz w inD).trans ?_
    rw [dist_comm z]
    exact mul_le_mul_of_nonneg_left ((mem_closedBall.mp near).trans ht.2.le)
      (mul_nonneg hp.pos.le hp.M_nonneg)
  have inA : w ∈ A := by
    by_contra k
    have on : w ∈ sphere (0:ℂ) 1 := (mem_closedBall.mp inD).antisymm (not_lt.mp k)
    exact (dist_pos.mp (high.trans_le big))
      ((hp.rim ⟨w,on⟩).trans (fill_circle u ⟨w,on⟩).symm)
  refine ⟨w, (mem_closedBall.mp near).antisymm (not_lt.mp fun lt => hw.2 ?_), inA, big⟩
  exact mem_interior_iff_mem_nhds.mpr
    (inter_mem (closedBall_mem_nhds_of_mem lt) (closedBall_mem_nhds_of_mem inA))

end DiskData

variable [PairedData.{v}] [ChartContraction.{v}] [DiskEnergyBounds.{v}] [MeshCosts.Wash.{v}] [WeakCalculus.Scalar] [WeakCalculus.CapacityEstimate]

private theorem bounds (H : DiskData.Fold) :
    ∃ C > (0:ℝ),
      ∀ {X : Type v} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
        [DiskSpace X] [PureSpace X] {B : Form X} {b : ℝ} {f : ℂ → X} {u : C(Circle, X)} {M : ℝ},
      DiskData B b f u M →
      ∀ ρ ∈ Ioo (0:ℝ) (1/2), ∀ z ∈ D,
        dist (f z) (CAT.fill u z) / b ≤
          M * ρ + C * Real.sqrt (Real.log (2 / ρ) * rescaledCost B b f) := by
  obtain ⟨L,hL,res⟩ := WeakCalculus.CapacityEstimate.bound
  refine ⟨Real.sqrt (4 * L), by positivity, ?_⟩
  intro X m w s e d p B b f u M hp ρ r z hz
  rw [div_le_iff₀' hp.pos, mul_add, ← mul_assoc b M ρ]
  apply le_of_forall_pos_le_add
  intro δ hd
  obtain ⟨v, lip, high, off, int, cost⟩ := hp.clipped H hd
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add', sub_right_comm]

  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hp.pos.le,
    ← Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hp.pos.le]
  rcases le_total (dist (f z) (CAT.fill u z) - b*M*ρ - δ) 0 with h|h
  · exact h.trans (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  have low (t) (ht : t ∈ Ioo 0 ρ) : ∃ w ∈ sphere (1 : ℂ) t, v w ≤ 0 := by
    refine ⟨((1+t : ℝ) : ℂ), ?_, (off _ ?_).le⟩
    · simp [ht.1.le]
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact not_lt.mpr ((le_add_of_nonneg_right ht.1.le).trans (le_abs_self _))
  have dz : dist 1 z ≤ 2 := by
    apply (dist_triangle 1 0 z).trans
    rw [dist_zero_right,norm_one,dist_comm 0 z]
    linarith only [mem_closedBall.mp hz]
  have pass := res lip int r.1 (by linarith [r.2]) dz h low (fun t ht => by
    obtain ⟨w,hw,hw',val⟩ := hp.reach hz (by linarith only [h,hd]) t ht
    exact ⟨w,hw,(sub_le_sub_right val _).trans (high w hw')⟩)
  rw [sub_zero] at pass
  refine pass.trans ?_
  have log : 1 ≤ Real.log (2/ρ) := by
    rw [← Real.exp_le_exp, Real.exp_log (div_pos zero_lt_two r.1)]
    exact Real.exp_one_lt_three.le.trans ((le_div_iff₀ r.1).mpr (by linarith [r.2]))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (show 1 + Real.log (2/ρ) ≤ 2*Real.log (2/ρ) by linarith only [log]) hL.le)
    ((div_le_iff₀ zero_lt_two).mp cost) (integral_nonneg fun _ => sq_nonneg _)
    (by have := zero_le_one.trans log; positivity)).trans_eq ?_
  ring

private theorem touch (H : DiskData.Fold) : BoundaryError.{u,v} where
  approx := by
    obtain ⟨C,_,bound⟩ := bounds.{v} H
    intro K l k hk X _ _ _ _ _ _ B b f u c hp hJ ε he
    obtain ⟨d,hd,hd'⟩ : ∃ d : ℝ, 0 < d ∧ c < d := by
      obtain ⟨d,h⟩ := exists_gt (max 0 c)
      exact ⟨d,max_lt_iff.mp h⟩
    have shrink : Tendsto (fun i => 2 * Real.exp (-d * k i)) l (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (hk.const_mul_atTop_of_neg (neg_neg_of_pos hd))).const_mul 2
    have approx := ((Real.tendsto_exp_atBot.comp
      (hk.const_mul_atTop_of_neg (sub_neg.mpr hd'))).const_mul 2).add
        ((hJ.const_mul d).sqrt.const_mul C)
    simp only [mul_zero, Real.sqrt_zero, add_zero] at approx
    filter_upwards [hp,
      shrink.eventually (gt_mem_nhds (half_pos zero_lt_one)), approx.eventually (ge_mem_nhds he)]
      with i hp half lt z hz
    refine (bound hp _ ⟨?_,half⟩ z hz).trans ?_
    · positivity
    rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp]
    rw [Function.comp_apply, sub_mul, sub_eq_add_neg (c*_),
      ← neg_mul, Real.exp_add] at lt
    ring_nf at lt ⊢
    exact lt

theorem BoundaryError.of_prerequisites : BoundaryError.{u,v} :=
  touch fun _ hr => Heat.Clip.fraction hr

theorem splash (H : DiskData.Fold) : DiskErrorBound.{u,v} where
  bound := by
    obtain ⟨C,pos,bound⟩ := bounds.{v} H
    refine ⟨C,pos,fun a ha => ⟨1,zero_lt_one,?_⟩⟩
    intro X _ _ _ _ _ _ B b f u M hp ρ r z hz
    rw [one_mul]
    exact bound hp ρ ⟨r.1,by linarith [r.2,ha.1]⟩ z
      ((mem_closedBall.mp hz).trans ha.2.le)
  approx := by
    intro K l k hk X _ _ _ _ _ _ B b f u c hp hJ s hs hin ε he
    have := touch.{u,v} H
    filter_upwards [BoundaryError.approx hk hp hJ he] with i h z hz
    exact h z (ball_subset_closedBall (hin hz))

theorem DiskErrorBound.of_prerequisites : DiskErrorBound.{u,v} :=
  splash fun _ hr => Heat.Clip.fraction hr

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
