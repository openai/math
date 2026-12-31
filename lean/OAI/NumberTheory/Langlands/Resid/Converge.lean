module

public import OAI.NumberTheory.Langlands.Resid.Log
import OAI.Geometry.Langlands.Zoom.Growth
import OAI.NumberTheory.Langlands.Make
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.Probability.Langlands.Call

/-! Logarithms compute first-order pair geometry. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.Resid

open Geometry.Langlands Probability.Langlands

open _root_.MeasureTheory _root_.Filter Set Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}
variable {R : Type*} [CompleteLattice R] [Ranked R] (D : Resid o R)

private theorem call_sec {μ : Measure ℝ} [IsFiniteMeasure μ] (h : Integrable id μ)
    (s δ : ℝ) (hδ : 0 ≤ δ) :
    δ * μ.real (Ici s) ≤ callPayoff μ (s-δ) - callPayoff μ s := by
  rcases hδ.eq_or_lt with rfl | hδ
  · simp
  linarith [(callSecants_callPayoff h).upper_closed (sub_lt_self s hδ)]

public theorem image_lower (w : Set.Iic o) {h : ℝ} (hh : 0 ≤ h) :
    h * rk (D.image w) ≤ gap (shift w.val h) o := by
  rw [image_eq, D.rk_log]
  apply (call_sec (integrable_displacement o w) 0 h hh).trans
  rw [zero_sub, callPayoff_displacement, gap_shift_left]
  exact sub_le_self _ (callPayoff_nonneg ..)

private theorem image_limit (w : Iic o) (l : ℝ) (hl : 0 ≤ l) :
    Tendsto (fun t => gap (shift w.val (t*l)) o / t) (𝓝[>] 0) (𝓝 (l * rk (D.image w))) := by
  rw [image_eq, D.rk_log]
  rcases hl.eq_or_lt with rfl | hl
  · simp [gap_eq_zero.mpr w.property]
  have h : Tendsto (fun t => t * l) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h.mul_const l
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht hl
  refine (((gap_image_limit o w 0).comp h).const_mul l).congr ?_
  intro t
  rw [Function.comp_apply, gap_shift_left, neg_zero, shift_zero, inf_eq_right.mpr w.property]
  rw [← mul_div_assoc, mul_comm t l, mul_div_mul_left _ _ hl.ne']

variable [CutOK R] [MetricSpace X] [BTMetric X] [BT.Flat X]

private theorem log_upper (x y : X) (M : ℝ) (hM : rk (D.log x ⊔ D.log y) < M) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (rk (interp o x t ⊔ interp o y t) - rk o) / t < M := by
  let F := D.log x ⊔ D.log y
  let μ := F.law
  have i : Integrable id μ := F.l2.l1
  have mass : μ.real univ = BT.mass X := by
    rw [show μ = F.law from rfl, Score.law_real_univ, ← Score.law_real_univ (D.log o).toScore,
      D.law_log, displacement_univ]
  refine Zoom.upper (A := fun s => μ.real (Ici s)) (c := callPayoff μ) ?_ ?_
    (fun _ => callPayoff_nonneg ..) ?_ ?_ _ hM
  · intro s l hl
    unfold μ F
    rw [Score.law_real_Ici, Score2.toScore_sup, Score.ge_sup, D.ge_log, D.ge_log,
      ← D.image_sup]
    exact D.image_limit _ l hl
  · exact fun s δ h => call_sec i s δ h.le
  · refine (tendsto_callPayoff_add_atBot i).congr fun s => ?_
    rw [mass, add_comm]
  · intro z
    simp_rw [← callPayoff_displacement]
    exact tendsto_callPayoff_atTop (integrable_displacement o z)

public theorem tendsto_gap (x y : X) :
    Tendsto (fun t => gap (interp o x t) (interp o y t) / t) (𝓝[>] 0)
      (𝓝 (gap (D.log x) (D.log y))) := by
  have e : Ioc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := Ioc_mem_nhdsGT zero_lt_one
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [e] with t ht
    refine hb.trans_le ((le_div_iff₀' ht.1).mpr ?_)
    rw [← LogFormulas.gap_scale _ _ ht.1.le, ← log_interp _ _ ht.1.le ht.2,
      ← log_interp _ _ ht.1.le ht.2]
    exact D.gap_log _ _
  · intro b hb
    rw [gap_eq, D.rk_score y, gt_iff_lt, sub_lt_iff_lt_add] at hb
    filter_upwards [e, D.log_upper x y _ hb] with t ht h
    rw [div_lt_iff₀ ht.1] at h ⊢
    rw [gap_eq, BT.rk_interp _ _ ht.1.le ht.2]
    linarith

public theorem tendsto_d2 (x y : X) :
    Tendsto (fun t => dist (interp o x t) (interp o y t) / t) (𝓝[>] 0)
      (𝓝 ((D.log x).d2 (D.log y))) := by
  rw [← Score2.dist_eq, BTMetric.dist_eq_d₂]
  exact Zoom.dist_lim D.log_shift D.tendsto_gap x y

public theorem d2_log (x y : X) : (D.log x).d2 (D.log y) ≤ dist x y := by
  let := BT.cat X
  apply le_of_tendsto (D.tendsto_d2 x y)
  have e : Ioc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := Ioc_mem_nhdsGT zero_lt_one
  filter_upwards [e] with t ht
  apply (div_le_iff₀' ht.1).mpr
  simpa using dist_interp_interp_le o x o y ht.1.le ht.2

omit [BT.Flat X] in
public theorem norm_log (x : X) : (D.log x).pair (D.log x) = dist o x ^ 2 := by
  rw [Score.pair_self_eq_integral, law_log, integral_sq_displacement,
    BTMetric.dist_eq_d₂]

end OAI.NumberTheory.Langlands.Resid
