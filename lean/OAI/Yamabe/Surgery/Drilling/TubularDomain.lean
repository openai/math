module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import OAI.Yamabe.Surgery.Drilling.CapChart
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.Riemannian.Families
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.Gram.Basic

namespace OAI

/-!
# Exceptional-corner bay

Using the radius-ten chart for patching; activation coefficient.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Surgery.Drilling.Assembly

open Set Filter Topology
open Manifolds
open scoped Yamabe.NormedInstances
open scoped ContDiff

/-!
## Scales and depth change
-/

public section

/-- Clamp depth, reaching the minimum at time 1/4 before activation. -/
@[expose]
def depth (maxDepth : ℝ) (t : ℝ) : ℝ :=
  maxDepth - (maxDepth - 1.01) * Real.smoothTransition (4*t)

theorem depth_cd (d : ℝ) : ContDiff ℝ ∞ (depth d) :=
  contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))

theorem depth_mem {d : ℝ} (hd : 1.01 ≤ d) (t : ℝ) :
    depth d t ∈ Icc 1.01 d := by
  have h := Real.smoothTransition.nonneg (4*t)
  have h' := Real.smoothTransition.le_one (4*t)
  unfold depth
  constructor <;> nlinarith

theorem depth_zero (d : ℝ) : depth d 0 = d := by
  simp [depth]

theorem depth_late (d : ℝ) {t : ℝ} (ht : 1/4 ≤ t) : depth d t = 1.01 := by
  rw [depth, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem shrink {d : ℝ} (hd : 0 < d) :
    Tendsto (fun R : ℝ => Real.exp (-d * R)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hd))

theorem scales {r ε e : ℝ} (hr : 0 < r) (hε : 0 < ε) (he : 0 < e) :
    ∀ᶠ R : ℝ in atTop,
      1 ≤ R ∧ Real.exp (-R) / 40 * 10 ≤ r ∧ Real.exp (-ε * R) ≤ e/2 := by
  have hs : Tendsto (fun R : ℝ => Real.exp (-R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  filter_upwards [eventually_ge_atTop 1, hs.eventually (ge_mem_nhds hr),
    (shrink hε).eventually (ge_mem_nhds (half_pos he))] with R hR h1 h2
  exact ⟨hR, by linarith [show Real.exp (-R) ≤ r from h1], h2⟩

theorem exp_absorb {a b e : ℝ} (hab : a < b) (he : 0 < e) (C : ℝ) :
    ∀ᶠ R : ℝ in atTop,
      C * Real.exp (-b * R) ≤ e * Real.exp (-a * R) := by
  have s := (shrink (sub_pos.mpr hab)).const_mul C
  rw [mul_zero] at s
  filter_upwards [s.eventually (ge_mem_nhds he)] with R hR
  rw [show -b * R = -(b-a)*R + -a*R by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le

/-!
## Activation profiles

Time strengths of activation and taper. Support and derivative
properties of the radial spatial cutoff.
-/

@[expose] section

/-- Time-dependent strength of activation. -/
def act (t : ℝ) : ℝ := Real.smoothTransition (4*t-1)

/-- Taper parameter. The taper uses its initial value before 0,
its final value from 1 on. -/
def yaw (t : ℝ) : ℝ := 4*t-2

end

theorem act_cd : ContDiff ℝ ∞ act :=
  Real.smoothTransition.contDiff.comp (((contDiff_const).mul contDiff_id).sub contDiff_const)

theorem yaw_cd : ContDiff ℝ ∞ yaw :=
  ((contDiff_const).mul contDiff_id).sub contDiff_const

theorem act_mem (t : ℝ) : act t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem act_zero {t : ℝ} (h : t ≤ 1/4) : act t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem act_one {t : ℝ} (h : 1/2 ≤ t) : act t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem yaw_nonpos {t : ℝ} (h : t ≤ 1/2) : yaw t ≤ 0 := by
  unfold yaw; linarith

theorem act_ready (t : ℝ) : act t = 1 ∨ yaw t ≤ 0 :=
  (le_total (1/2) t).imp act_one yaw_nonpos

namespace DrillingDomain

/-- Radial cutoff on a Euclidean disk. -/
@[expose] def bump (z : ℂ) : ℝ := Real.smoothTransition (50 - ‖z‖^2)

theorem bump_mem (z : ℂ) : bump z ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem bump_one {z : ℂ} (h : ‖z‖ ≤ 7) : bump z = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg z])

theorem bump_zero {z : ℂ} (h : 8 ≤ ‖z‖) : bump z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

private theorem phi_cd : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (50-x)) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem bump_cd : ContDiff ℝ ∞ bump :=
  phi_cd.comp (contDiff_id.norm_sq ℝ)

private theorem bump_spin (z : ℂ) : fderiv ℝ bump z (Complex.I * z) = 0 := by
  have h := ((phi_cd.differentiable (by simp)) (‖z‖^2)).hasFDerivAt.comp z
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  change HasFDerivAt bump _ z at h
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  have orth : inner ℝ z (Complex.I * z) = 0 := by
    rw [Complex.inner]
    simp
    ring
  simp [orth]

/-- The derivative is bounded in terms of the horizontal difference,
since all the dependence is radial. -/
theorem bump_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ 10 → ∀ v : ℂ, ∀ a : ℝ,
      |fderiv ℝ bump z v| ≤ C * ‖v + a • (Complex.I * z)‖ := by
  have h := bump_cd.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 10).exists_bound_of_continuousOn h.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 (by simp)), fun z hz v a => ?_⟩
  have hd : fderiv ℝ bump z (v + a • (Complex.I * z)) = fderiv ℝ bump z v := by
    rw [map_add, map_smul, bump_spin, smul_zero, add_zero]
  rw [← hd, ← Real.norm_eq_abs]
  exact ((fderiv ℝ bump z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (hC z (by simpa using hz)) (norm_nonneg _))

end DrillingDomain
end

/-!
## The chart and cutoff
-/

public section

theorem act_smooth : Smooth ⊤ act := .of_contDiff act_cd

theorem yaw_smooth : Smooth ⊤ yaw := .of_contDiff yaw_cd

/-- A cap chart with room to activate and taper. -/
structure DrillingDomain (X : Type) [TopologicalSpace X] [Space X] where
  c : AmbientCapPoint → X
  chart : CornerChart 10 c

namespace DrillingDomain

variable {X : Type} [TopologicalSpace X] [Space X]

@[expose] def disk (r : ℝ) : Set AmbientCapPoint := {w | ‖w.1‖ < r}

theorem disk_open (r : ℝ) : IsOpen (disk r) :=
  isOpen_lt (continuous_fst.norm) continuous_const

theorem disk_mono {r s : ℝ} (h : r ≤ s) : disk r ⊆ disk s :=
  fun _ hw => lt_of_lt_of_le hw h

variable (k : DrillingDomain X)

@[expose] def zone (r : ℝ) : Set X := k.c '' disk r

@[expose] def back : X → AmbientCapPoint := Function.invFunOn k.c (disk 10)

variable {r s : ℝ} {w : AmbientCapPoint} {x : X}

theorem injective : InjOn k.c (disk 10) :=
  fun _ hv _ hw => k.chart.inj hv hw

theorem localDiffeomorphismAt (hw : w ∈ disk 10) : LocalDiffeomorphismAt ⊤ k.c w := k.chart.la w hw

theorem back_c (hw : w ∈ disk 10) : k.back (k.c w) = w :=
  k.injective.leftInvOn_invFunOn hw

theorem invLocalDiffeomorphismAt (hw : w ∈ disk 10) : LocalInverseAt ⊤ k.c k.back w :=
  (k.localDiffeomorphismAt hw).of_left <| ((disk_open _).eventually_mem hw).mono (fun _ => k.back_c)

theorem cz (hw : w ∈ disk r) : k.c w ∈ k.zone r :=
  mem_image_of_mem _ hw

theorem back_localDiffeomorphismAt (hx : x ∈ k.zone 10) : LocalDiffeomorphismAt ⊤ k.back x := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact (k.invLocalDiffeomorphismAt hw).symm.localDiffeomorphismAt

theorem zone_mono (h : r ≤ s) : k.zone r ⊆ k.zone s :=
  image_mono (disk_mono h)

theorem zone_open (hr : r ≤ 10) : IsOpen (k.zone r) := by
  refine isOpen_iff_mem_nhds.mpr fun _ ⟨w, hw, he⟩ => ?_
  rw [← he, ← (k.localDiffeomorphismAt (disk_mono hr hw)).map_nhds_eq]
  exact image_mem_map ((disk_open _).mem_nhds hw)

/-- Near any point, either we can use cap coordinates, or we
are outside the zone of modification. -/
theorem cover [T2Space X] (x : X) :
    x ∈ k.zone 10 ∨ ∀ᶠ y in 𝓝 x, y ∉ k.zone 8 := by
  refine or_iff_not_imp_left.mpr fun hx => ?_
  let K : Set AmbientCapPoint := Metric.closedBall 0 8 ×ˢ univ
  have hcomp : IsCompact K := (isCompact_closedBall ..).prod isCompact_univ
  have sub : disk 8 ⊆ K := fun w hw =>
    ⟨mem_closedBall_zero_iff.mpr (le_of_lt hw), mem_univ _⟩
  have sub' : K ⊆ disk 10 := fun w hw =>
    lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw.1) (by norm_num)
  have hcont : ContinuousOn k.c K := fun w hw =>
    (k.localDiffeomorphismAt (sub' hw)).continuousAt.continuousWithinAt
  filter_upwards [(hcomp.image_of_continuousOn hcont).isClosed.isOpen_compl.mem_nhds
    (mt (image_mono sub' (a := x)) hx)] with y hy using fun h => hy (image_mono sub h)

/-- Radial cutoff for activation; 1 through radius 7, then
transitions to 0 before 8. -/
@[expose] def bell : X → ℝ :=
  (k.zone 10).indicator fun x => bump (k.back x).1

@[expose] def sigma (t : ℝ) (x : X) : ℝ :=
  1 - act t * k.bell x

theorem bell_c (hw : w ∈ disk 10) : k.bell (k.c w) = bump w.1 := by
  rw [bell, indicator_of_mem (k.cz hw)]
  exact congrArg (bump ∘ Prod.fst) (k.back_c hw)

theorem bell_mem (x) : k.bell x ∈ Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ k.zone 10
  · obtain ⟨w, hw, rfl⟩ := hx
    rw [k.bell_c hw]
    exact bump_mem _
  · rw [bell, indicator_of_notMem hx]
    exact left_mem_Icc.mpr zero_le_one

theorem bell_out (hx : x ∉ k.zone 8) : k.bell x = 0 := by
  by_cases h : x ∈ k.zone 10
  · obtain ⟨w, hw, rfl⟩ := h
    rw [k.bell_c hw]
    exact bump_zero <| le_of_not_gt fun h => hx (k.cz h)
  · exact indicator_of_notMem h _

theorem sigma_c (t : ℝ) (hw : w ∈ disk 10) :
    k.sigma t (k.c w) = 1 - act t * bump w.1 := by
  rw [sigma, k.bell_c hw]

theorem sigma_inner (t : ℝ) (hw : ‖w.1‖ ≤ 7) :
    k.sigma t (k.c w) = 1 - act t := by
  rw [k.sigma_c t (lt_of_le_of_lt hw (by norm_num)), bump_one hw, mul_one]

theorem sigma_out (t : ℝ) (hx : x ∉ k.zone 8) : k.sigma t x = 1 := by
  rw [sigma, k.bell_out hx, mul_zero, sub_zero]

theorem sigma_mem (t x) : k.sigma t x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ((mul_le_of_le_one_left (k.bell_mem x).1 (act_mem t).2).trans (k.bell_mem x).2),
   sub_le_self _ (mul_nonneg (act_mem t).1 (k.bell_mem x).1)⟩

variable [T2Space X]

theorem bell_smooth : Smooth ⊤ k.bell := by
  intro x
  rcases k.cover x with hx | hout
  · refine ((Smooth.of_contDiff bump_cd).comp_smoothAt
      (k.back_localDiffeomorphismAt hx).smoothAt.fst).congr_of_eventuallyEq ?_
    filter_upwards [(k.zone_open le_rfl).mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  · refine (smoothAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    exact hout.mono fun _ => k.bell_out

theorem sigma_smooth (t : ℝ) : Smooth ⊤ (k.sigma t) :=
  smooth_const.sub (smooth_const.mul k.bell_smooth)

theorem sigma_joint : Smooth ⊤ (fun p : ℝ × X => k.sigma p.1 p.2) :=
  smooth_const.sub ((act_smooth.comp smooth_fst).mul (k.bell_smooth.comp smooth_snd))

end DrillingDomain
end

/-!
## Patching cap geometry

On the old filling, we have a path g of metrics with prescribed fixed
form on the cap chart. We also have a path θ of coframes on the model
disk. It induces the prescribed metric there at early times, and always
on the outer annulus. Install this local path, leaving the exterior
unchanged.

For keeping fixed the bundle markings we also want tangent isometries
between metrics in the patched path. Use frame transport inside, Gram
transport outside; they agree in the overlap since the frames there are
time-independent.
-/

public section

namespace DrillingDomain

venue X E4

variable (k : DrillingDomain X)

@[expose] section
open Classical

variable (g : ℝ → Riemannian X) (θ : ℝ → Solder AmbientCapPoint E4)

structure Patchable : Prop where
  g_smooth : Riemannian.MetricFamily ⊤ g
  frame : Solder.RegularFamily 1 ⊤ θ
  agrees (t : ℝ) (w) (hw : w ∈ disk 10) :
    yaw t ≤ 0 ∨ 6 ≤ ‖w.1‖ → Riemannian.pull k.c (g t) w = (θ t).metric w
  fixed (t : ℝ) (w : AmbientCapPoint) : 6 ≤ ‖w.1‖ → θ t w = θ 1 w

def frame (t : ℝ) : Solder X E4 :=
  Solder.pull k.back (θ t)

def patch (t : ℝ) : Riemannian X :=
  (k.zone 10).piecewise (k.frame θ t).metric (g t)

def viaFrame (t : ℝ) (x : X) : E4 →L[ℝ] E4 :=
  (k.frame θ 1 x).inverse ∘L k.frame θ t x

def viaGram (t : ℝ) (x : X) : E4 →L[ℝ] E4 :=
  (k.patch g θ t x).transport (k.patch g θ 1 x)

def send (t : ℝ) : X → E4 →L[ℝ] E4 :=
  (k.zone 10).piecewise (k.viaFrame θ t) (k.viaGram g θ t)

end

variable {w : AmbientCapPoint} {x : X}

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X]

theorem diff_cancel (hw : w ∈ disk 10) :
    diff k.back (k.c w) ∘L diff k.c w = ContinuousLinearMap.id ℝ _ := by
  have i := (k.invLocalDiffeomorphismAt hw).of_le (show 1 ≤ ⊤ from le_top)
  rw [← diff_comp i.inv_smoothAt i.smoothAt,
      diff_congr (show k.back ∘ k.c =ᶠ[𝓝 w] id from i.left), diff_id]

theorem diff_cancel' (hw : w ∈ disk 10) :
    diff k.c w ∘L diff k.back (k.c w) = ContinuousLinearMap.id ℝ _ := by
  have i := (k.invLocalDiffeomorphismAt hw).symm.of_le (show 1 ≤ ⊤ from le_top)
  have h := diff_comp i.inv_smoothAt i.smoothAt
  rw [diff_congr (show k.c ∘ k.back =ᶠ[𝓝 (k.c w)] id from i.left), diff_id,
      k.back_c hw] at h
  exact h.symm

theorem diff_inv (hw : w ∈ disk 10) : (diff k.c w).IsInvertible :=
  .of_inverse (k.diff_cancel' hw) (k.diff_cancel hw)

theorem diff_back_inv (hx : x ∈ k.zone 10) : (diff k.back x).IsInvertible := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact .of_inverse (k.diff_cancel hw) (k.diff_cancel' hw)

theorem diff_surjective (hw : w ∈ disk 10) : Function.Surjective (diff k.c w) :=
  (k.diff_inv hw).surjective

end

variable (g : ℝ → Riemannian X) (θ : ℝ → Solder AmbientCapPoint E4) (t : ℝ)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem frame_c (hw : w ∈ disk 10) :
    k.frame θ t (k.c w) ∘L diff k.c w = θ t w := by
  change ((θ t (k.back (k.c w))) ∘L diff k.back (k.c w)) ∘L _ = _
  rw [k.back_c hw, ContinuousLinearMap.comp_assoc, k.diff_cancel hw]
  rfl

open Classical in
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem patch_in (hx : x ∈ k.zone 10) :
    k.patch g θ t x = (k.frame θ t).metric x :=
  piecewise_eq_of_mem _ _ _ hx

open Classical in
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem send_in (hx : x ∈ k.zone 10) :
    k.send g θ t x = k.viaFrame θ t x :=
  piecewise_eq_of_mem _ _ _ hx

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem pull_patch (hw : w ∈ disk 10) :
    Riemannian.pull k.c (k.patch g θ t) w = (θ t).metric w := by
  change Gram.pull (diff k.c w) (k.patch g θ t (k.c w)) = _
  rw [k.patch_in g θ t (k.cz hw)]
  unfold Solder.metric
  rw [Gram.pull_pull, k.frame_c θ t hw]

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem of_pull_eq {a b : Riemannian X} (hw : w ∈ disk 10)
    (h : Riemannian.pull k.c a w = Riemannian.pull k.c b w) : a (k.c w) = b (k.c w) := by
  ext u v
  obtain ⟨u, rfl⟩ := k.diff_surjective hw u
  obtain ⟨v, rfl⟩ := k.diff_surjective hw v
  change Gram.pull (diff k.c w) (a (k.c w)) = Gram.pull (diff k.c w) (b (k.c w)) at h
  rw [← Gram.pull_apply, ← Gram.pull_apply, h]

namespace Patchable

variable {k g θ} (p : k.Patchable g θ)
include p

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem same (h : yaw t ≤ 0 ∨ x ∉ k.zone 6) :
    k.patch g θ t x = g t x := by
  classical
  by_cases hx : x ∈ k.zone 10
  · obtain ⟨w, hw, rfl⟩ := hx
    apply k.of_pull_eq hw
    rw [k.pull_patch g θ t hw]
    exact (p.agrees t _ hw (h.imp_right fun hx =>
      le_of_not_gt fun h => hx (k.cz h))).symm
  · exact piecewise_eq_of_notMem _ _ _ hx

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem same_nhds (hx : ∀ᶠ y in 𝓝 x, y ∉ k.zone 8) :
    (fun q : ℝ × X => k.patch g θ q.1 q.2) =ᶠ[𝓝 (t,x)] (fun q => g q.1 q.2) := by
  filter_upwards [continuousAt_snd.eventually hx] with q hq
  exact p.same _ (Or.inr fun h => hq (k.zone_mono (by norm_num) h))

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem same_pos (hx : 0 < k.sigma t x) :
    k.patch g θ t x = g t x := by
  apply p.same
  rcases act_ready t with ha | ht
  · right
    rintro ⟨w, hw, rfl⟩
    rw [k.sigma_inner t (le_trans (le_of_lt hw) (by norm_num)), ha, sub_self] at hx
    exact lt_irrefl _ hx
  · exact Or.inl ht

omit [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized
    X] in
theorem same_nhds_pos (hx : 0 < k.sigma t x) :
    (fun q : ℝ × X => k.patch g θ q.1 q.2) =ᶠ[𝓝 (t,x)] (fun q => g q.1 q.2) := by
  have pos : ∀ᶠ q in 𝓝 (t,x), 0 < k.sigma q.1 q.2 :=
    k.sigma_joint.continuous.continuousAt.eventually (lt_mem_nhds hx)
  filter_upwards [pos] with q hq
  exact p.same_pos _ hq

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem frame_fixed (hx : x ∈ k.zone 10) (h : x ∉ k.zone 6) :
    k.frame θ t x = k.frame θ 1 x := by
  obtain ⟨w, hw, rfl⟩ := hx
  unfold DrillingDomain.frame Solder.pull Solder.pullWithin
  rw [k.back_c hw, p.fixed t _ (le_of_not_gt fun h' => h (k.cz h'))]

end Patchable
end DrillingDomain
end

end Yamabe.Surgery.Drilling.Assembly

end

end OAI
