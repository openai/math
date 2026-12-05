module

public import OAI.Yamabe.TorusCap.DiskBundle.Coframe
public import OAI.Yamabe.TorusCap.DiskBundle.Shift
public import OAI.Yamabe.TorusCap.DiskBundle.Space
public import OAI.Yamabe.TorusCap.BoundaryHolonomyLoop
public import OAI.Yamabe.Localization.CoreChartBasic
public import OAI.Yamabe.Localization.CoreGeometry
public import OAI.Yamabe.Manifolds.FiniteProducts
public import OAI.Yamabe.Manifolds.Riemannian.Metric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra

namespace OAI

/-!
# Geometry and sweeps
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy.CoreEstimates

/-!
## Core ball geometry and straight strips

The pocket at tangential scale h. Centers in a bounded box; uniform
injective-ball radius linear in h. The short periods y and z swept
straight to twice-a and b have straight physical lifts in this box.
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances

private lemma normal_sq (w : E4) :
    ‖(channels w).1‖ ^ 2 = (w 0) ^ 2 + (w 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, channels_apply, sq, sq]

private lemma split_sq (w : E4) :
    ‖w‖ ^ 2 = ‖(channels w).1‖ ^ 2 + ((channels w).2.1) ^ 2 + ((channels w).2.2) ^ 2 := by
  rw [normal_sq, Rn.norm_sq_eq_sum]
  simp [channels_apply, Fin.sum_univ_succ]
  ring

private lemma norm_le {w : E4} {b : ℝ}
    (h₁ : ‖(channels w).1‖ ≤ b) (h₂ : ‖(channels w).2‖ ≤ b) :
    ‖w‖ ≤ 2 * b := by
  have hb : 0 ≤ b := (norm_nonneg _).trans h₁
  rw [← sq_le_sq₀ (by positivity) (by positivity), split_sq]
  have ⟨ha, hb'⟩ := max_le_iff.mp h₂
  rw [Real.norm_eq_abs] at ha hb'
  linarith [sq_le_sq' ((neg_nonpos.mpr hb).trans (norm_nonneg _) : -b ≤ ‖(channels w).1‖) h₁,
    sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2,
    sq_le_sq' (abs_le.mp hb').1 (abs_le.mp hb').2,
    sq_nonneg b]

private lemma normal_le (w : E4) : ‖(channels w).1‖ ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), split_sq]
  linarith [sq_nonneg (channels w).2.1, sq_nonneg (channels w).2.2]

private lemma tangent_le (w : E4) : ‖(channels w).2‖ ≤ ‖w‖ :=
  max_le (Rn.norm_apply_le w 1) (Rn.norm_apply_le w 3)

structure Scale (c C h : ℝ) (M : TangentialFrame) : Prop where
  cPos : 0 < c
  cLt : c < 1
  constant_ge_one : 1 ≤ C
  hPos : 0 < h
  hLe : h ≤ 1
  upper : ‖M.toContinuousLinearMap‖ ≤ C * h
  lower : h * ‖M.symm.toContinuousLinearMap‖ ≤ C

def step (c C : ℝ) : ℝ := c / (8 * C)

def box (c C h : ℝ) : Set E4 :=
  {w | ‖w‖ ≤ 10 * C ∧ ‖(channels w).1‖ ≤ c * h / 2}

lemma step_pos {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    0 < step c C := by unfold step; positivity

namespace Scale

variable {c C h : ℝ} {M : TangentialFrame}
variable (q : Scale c C h M)
include q

lemma CPos : 0 < C := one_pos.trans_le q.constant_ge_one

lemma radius_pos : 0 < step c C * h :=
  mul_pos (step_pos q.cPos q.CPos) q.hPos

lemma radius_le : step c C * h ≤ c / 8 := by
  unfold step
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos (by norm_num) q.CPos) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left (q.hLe.trans q.constant_ge_one) q.cPos.le]

lemma half_le : c * h / 2 ≤ c / 2 :=
  div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left q.hLe q.cPos.le).trans_eq (mul_one c))
    (by norm_num)

lemma box_tube : box c C h ⊆ tube c :=
  fun _ hw => (hw.2.trans q.half_le).trans_lt (half_lt_self q.cPos)

lemma ball_tube {w : E4} (hw : w ∈ box c C h) :
    Metric.ball w (step c C * h) ⊆ tube c := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hd := (normal_le (x-w)).trans_lt (hx.trans_le q.radius_le)
  rw [map_sub, Prod.fst_sub] at hd
  change ‖(channels x).1‖ < c
  calc
    _ ≤ ‖(channels x).1 - (channels w).1‖ + ‖(channels w).1‖ := norm_le_norm_sub_add _ _
    _ < c / 8 + c / 2 := add_lt_add_of_lt_of_le hd (hw.2.trans q.half_le)
    _ < c := by linarith [q.cPos]

private lemma tangent_close {w x y : E4} (hx : x ∈ Metric.ball w (step c C * h))
    (hy : y ∈ Metric.ball w (step c C * h)) :
    ‖M.symm (channels x).2 - M.symm (channels y).2‖ ≤ 1 / 4 := by
  have hd := (dist_triangle x w y).trans_lt
    (add_lt_add hx (by rw [dist_comm]; exact hy : dist w y < step c C * h))
  rw [dist_eq_norm] at hd
  rw [← map_sub, ← Prod.snd_sub, ← map_sub]
  calc
    _ ≤ ‖M.symm.toContinuousLinearMap‖ * ‖(channels (x-y)).2‖ :=
      M.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖M.symm.toContinuousLinearMap‖ * (step c C * h + step c C * h) := by
      gcongr
      exact (tangent_le _).trans hd.le
    _ = (h * ‖M.symm.toContinuousLinearMap‖) * (2 * step c C) := by ring
    _ ≤ C * (2 * step c C) :=
      mul_le_mul_of_nonneg_right q.lower (mul_nonneg (by norm_num) (step_pos q.cPos q.CPos).le)
    _ = c / 4 := by unfold step; field_simp [q.CPos.ne']; ring
    _ ≤ _ := by linarith [q.cLt]

omit q in
private lemma period_eq {a b : ℝ} (he : (a : UnitAddCircle) = b)
    (hd : |a - b| < 1) : a = b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at he
  obtain ⟨n, h⟩ := he
  simp at h
  rw [← h] at hd
  have : |n| < 1 := by exact_mod_cast hd
  have : n = 0 := by rw [abs_lt] at this; omega
  subst n
  push_cast at h
  linarith

lemma ball_inj {w : E4} (hw : w ∈ box c C h) :
    InjOn (coreMap M) (Metric.ball w (step c C * h)) := by
  intro x hx y hy he
  have hval := congrArg DiskBundle.val he
  rw [coreMap_val M (tube_mono q.cLt.le (q.ball_tube hw hx)),
    coreMap_val M (tube_mono q.cLt.le (q.ball_tube hw hy)),
    Prod.mk.injEq, Prod.mk.injEq] at hval
  rcases hval with ⟨hz, ha, hb⟩
  have hd := q.tangent_close hx hy
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs,
    max_le_iff] at hd
  have ha' := period_eq ha (by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [hd.1])
  have he : M.symm (channels x).2 = M.symm (channels y).2 :=
    Prod.ext (mul_left_cancel₀ (by norm_num) ha') (period_eq hb (hd.2.trans_lt (by norm_num)))
  rw [he] at hz
  exact channels.injective (Prod.ext
    (mul_left_cancel₀ (by exact Circle.coe_ne_zero _) hz)
    (M.symm.injective he))

end Scale

/-- The period a·y+b·z, based at o. -/
def short (o : Tor3) (a b t : ℝ) : Tor3 :=
  ![o 0, o 1 + ((t*a : ℝ) : UnitAddCircle), o 2 + ((t*b : ℝ) : UnitAddCircle)]

/-- At the core this represents p.nat times a and b. -/
def target (p : Slope) (a b t : ℝ) : DiskBundle :=
  DiskBundle.core ((((p.nat : ℝ) * (t*a) : ℝ) : UnitAddCircle), ((t*b : ℝ) : UnitAddCircle))

private def period (M : TangentialFrame) (a b : ℝ) : E4 :=
  channels.symm (0, M (a, b))

private lemma period_mul (M : TangentialFrame) (a b t : ℝ) :
    t • period M a b = period M (t*a) (t*b) := by
  unfold period
  rw [← map_smul, Prod.smul_mk, smul_zero, ← map_smul]
  rfl

private lemma period_integer (M : TangentialFrame) {a b : ℝ}
    (ha : (a : UnitAddCircle) = 0) (hb : (b : UnitAddCircle) = 0) (w : E4) :
    coreMap M (w + period M a b) = coreMap M w := by
  simp [coreMap, period, coreRaw, two_mul, ha, hb]

private def start (M : TangentialFrame) (r x y z : ℝ) : E4 :=
  channels.symm ((r : ℂ) * AddCircle.toCircle (((x/2 : ℝ) : UnitAddCircle)), M (x/2+y, z))

private lemma start_normal (M : TangentialFrame) (r x y z : ℝ) :
    ‖(channels (start M r x y z)).1‖ = |r| := by
  simp [start]

private lemma start_add (M : TangentialFrame) (r x y z a b : ℝ) :
    start M r x y z + period M a b = start M r x (y+a) (z+b) := by
  unfold start period
  rw [← map_add, Prod.mk_add_mk, add_zero, ← map_add, Prod.mk_add_mk, add_assoc]

lemma val_inj : Function.Injective DiskBundle.val :=
  fun _ _ e => by
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    exact Prod.ext (Subtype.ext h₁) h₂

private lemma core_start (M : TangentialFrame) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (x y z : ℝ) :
    coreMap M (start M r x y z) =
      DiskBundle.ann .old (r, ![(x : UnitAddCircle), (y : UnitAddCircle), (z : UnitAddCircle)]) := by
  apply val_inj
  have htube : start M r x y z ∈ tube 1 := by
    unfold tube
    rw [mem_ofPred, start_normal, abs_of_nonneg hr.1]
    exact hr.2
  rw [coreMap_val M htube, DiskBundle.val_ann _ _ ⟨hr.1, hr.2.le⟩]
  simp [start, DiskBundle.markedPolar, DiskBundle.polar, Slope.nat]

  constructor
  · rw [mul_left_comm, ← Circle.coe_mul, ← AddCircle.toCircle_add,
      add_assoc, neg_add_cancel, add_zero]
  · rw [show 2 * (x/2+y) = x + (y+y) by ring]
    simp [two_smul]

lemma representative (u : UnitAddCircle) :
    ∃ x : ℝ, |x| ≤ 1 ∧ (x : UnitAddCircle) = u := by
  let a := AddCircle.equivIco 1 0 u
  refine ⟨a, ?_, AddCircle.coe_equivIco⟩
  rw [abs_of_nonneg a.2.1]
  simpa using a.2.2.le

namespace Scale

variable {c C h : ℝ} {M : TangentialFrame}
variable (q : Scale c C h M)
include q

private lemma period_bound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ‖period M a b‖ ≤ 2 * (C * h) := by
  apply norm_le
  · simpa [period] using mul_nonneg q.CPos.le q.hPos.le
  · simp only [period, ContinuousLinearEquiv.apply_symm_apply]
    exact (M.toContinuousLinearMap.le_of_opNorm_le q.upper _).trans
      (mul_le_of_le_one_right (mul_nonneg q.CPos.le q.hPos.le) (max_le ha hb))

lemma half_mem : c*h/2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨half_pos (mul_pos q.cPos q.hPos), q.half_le.trans_lt ((half_lt_self q.cPos).trans q.cLt)⟩

private lemma start_bound {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    ‖start M (c*h/2) x y z‖ ≤ 4 * (C * h) := by
  rw [show 4 * (C * h) = 2 * (C*h*2) by ring]
  apply norm_le
  · rw [start_normal, abs_of_pos q.half_mem.1]
    nlinarith [mul_le_mul_of_nonneg_right (q.cLt.le.trans q.constant_ge_one) q.hPos.le,
      mul_pos q.CPos q.hPos]
  · simp only [start, ContinuousLinearEquiv.apply_symm_apply]
    apply (M.toContinuousLinearMap.le_of_opNorm_le q.upper _).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg q.CPos.le q.hPos.le)
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    refine ⟨(abs_add_le _ _).trans ?_, hz.trans (by norm_num)⟩
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith

end Scale

def straight (u v : E4) (p : ℝ × ℝ) : E4 :=
  (1 - p.1) • u + p.2 • v

def Sweeps (p : Slope) (r : ℝ) (cover : E4 → DiskBundle) (K : Set E4) (D : ℝ) : Prop :=
  ∀ (o : Tor3) {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 →
    (a : UnitAddCircle) = 0 → (b : UnitAddCircle) = 0 →
    ∃ u v : E4, ‖u‖ ≤ D ∧ ‖v‖ ≤ D ∧
      MapsTo (straight u v) (Icc 0 1 ×ˢ Icc 0 1) K ∧
      (∀ t, cover (straight u v (0, t)) =
        DiskBundle.ann p (r, short o a b t)) ∧
      (∀ t, cover (straight u v (1, t)) = target p a b t) ∧
      (∀ s, cover (straight u v (s, 1)) = cover (straight u v (s, 0)))

theorem Scale.sweeps {c C h : ℝ} {M : TangentialFrame} (q : Scale c C h M) :
    Sweeps .old (c*h/2) (coreMap M) (box c C h) (4*(C*h)) := by
  intro o a b ha hb ha0 hb0
  obtain ⟨x, hx, ex⟩ := representative (o 0)
  obtain ⟨y, hy, ey⟩ := representative (o 1)
  obtain ⟨z, hz, ez⟩ := representative (o 2)
  let u := start M (c*h/2) x y z
  let v := period M a b
  have hu : ‖u‖ ≤ _ := q.start_bound hx hy hz
  have hv : ‖v‖ ≤ _ := q.period_bound ha hb
  refine ⟨u, v, hu, hv.trans (by linarith [norm_nonneg v]), ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨⟨hs, hs'⟩, ⟨ht, ht'⟩⟩
    have h1 : |1-s| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hs')]; exact sub_le_self _ hs
    have h2 : |t| ≤ 1 := (abs_of_nonneg ht).trans_le ht'
    change (1-s) • u + t • v ∈ _
    constructor
    · apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [mul_le_of_le_one_left (norm_nonneg u) h1,
        mul_le_of_le_one_left (norm_nonneg v) h2,
        mul_le_of_le_one_right q.CPos.le q.hLe, q.CPos]
    · have hn : (channels v).1 = 0 := by simp [v, period]
      rw [map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hn,
        smul_zero, add_zero, norm_smul]
      unfold u
      rw [start_normal, abs_of_pos q.half_mem.1]
      exact mul_le_of_le_one_left q.half_mem.1.le h1
  · intro t
    simp only [straight, u, v, sub_zero, one_smul]
    rw [period_mul, start_add, core_start M ⟨q.half_mem.1.le, q.half_mem.2⟩]
    simp [short, ex, ey, ez]
  · intro t
    simp only [straight, v, sub_self, zero_smul, zero_add, period_mul]
    exact coreMap_core M _ _
  · intro s
    simp only [straight, v, one_smul, zero_smul, add_zero]
    exact period_integer M ha0 hb0 _

end

/-!
Straight sweeps at both endpoints via polar annulus chart.
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances

def endPre (w : E4) : ℝ × Tor3 :=
  (w 0, ![(w 1 : UnitAddCircle), (w 2 : UnitAddCircle), (w 3 : UnitAddCircle)])

def endCover (p : Slope) : E4 → DiskBundle :=
  DiskBundle.ann p ∘ endPre

def endDom : Set E4 := {w | w 0 ∈ Icc 0 1}
def endBox : Set E4 := Metric.closedBall 0 4 ∩ endDom

theorem endBox_compact : IsCompact endBox :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_Icc.preimage (E4.proj 0).continuous)

private lemma sq_le_one {x : ℝ} (h : |x| ≤ 1) :
    x^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h

private lemma norm_mk {r x y z : ℝ} (hr : |r| ≤ 1) (hx : |x| ≤ 1)
    (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    ‖E4.mk r x y z‖ ≤ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), E4.norm_sq_eq_sum]
  simp [Fin.sum_univ_succ]
  linarith [sq_le_one hr, sq_le_one hx, sq_le_one hy, sq_le_one hz]

theorem end_sweeps (p : Slope) :
    Sweeps p 1 (endCover p) endBox 2 := by
  intro o a b ha hb ha0 hb0
  obtain ⟨x, hx, ex⟩ := representative (o 0)
  obtain ⟨y, hy, ey⟩ := representative (o 1)
  obtain ⟨z, hz, ez⟩ := representative (o 2)
  let u := E4.mk 1 x y z
  let v := E4.mk 0 0 a b
  have hu : ‖u‖ ≤ 2 := norm_mk (by simp) hx hy hz
  have hv : ‖v‖ ≤ 2 := norm_mk (by simp) (by simp) ha hb
  refine ⟨u, v, hu, hv, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨⟨hs, hs'⟩, ⟨ht, ht'⟩⟩
    have hs0 := sub_nonneg.mpr hs'
    have hs1 := sub_le_self (1 : ℝ) hs
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right, straight]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg ht]
      nlinarith
    · simpa [endDom, straight, u, v] using And.intro hs0 hs1
  · intro t
    simp [endCover, endPre, straight, u, v, ex, ey, ez, short]
  · intro t
    apply val_inj
    simp [endCover, endPre, straight, v]
    rw [DiskBundle.val_ann _ _ (by simp)]
    simp [DiskBundle.markedPolar, DiskBundle.polar, target, DiskBundle.val, DiskBundle.diskCoordinate, DiskBundle.core]
  · intro s
    simp [endCover, endPre, straight, v, ha0, hb0]

end

/-!
## Straight sweeps give cheap homotopies

Cost density is curvature size times both speeds. Conditions on a
covering map, a limit on its speed scale and pointwise curvature control
give homotopy bounds over both endpoint and path application.
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances

abbrev square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- Homotopies from short loops to core powers with bounded cost density. -/
def BoundedHomotopies (p : Slope) (r : ℝ) (θ : Solder DiskBundle E4) (d : DiskBundle → ℝ)
    (η : ℝ) : Prop :=
  ∀ (o : Tor3) {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 →
    (a : UnitAddCircle) = 0 → (b : UnitAddCircle) = 0 →
    ∃ γ : ℝ × ℝ → DiskBundle, SmoothOn ⊤ γ square ∧
      (∀ t, γ (0, t) = DiskBundle.ann p (r, short o a b t)) ∧
      (∀ t, γ (1, t) = target p a b t) ∧
      (∀ s, γ (s, 1) = γ (s, 0)) ∧
      (∀ x ∈ square, d (γ x) * ‖θ (γ x) (diffWithin γ square x (1, 0))‖ *
        ‖θ (γ x) (diffWithin γ square x (0, 1))‖ ≤ η)

private lemma ud_square : UniqueDiffOn ℝ square :=
  fun _ hx => (uniqueDiffOn_Icc one_pos _ hx.1).prod (uniqueDiffOn_Icc one_pos _ hx.2)

private lemma smooth_straight (u v : E4) {n} : Smooth n (straight u v) := by
  apply smooth_iff.mpr
  unfold straight
  fun_prop

private lemma diff_straight (u v : E4) {x : ℝ × ℝ} (hx : x ∈ square) (y : ℝ × ℝ) :
    diffWithin (straight u v) square x y = (-y.1) • u + y.2 • v := by
  have h : HasFDerivAt (𝕜 := ℝ) (straight u v) _ x :=
    (((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x).sub hasFDerivAt_fst).smul (hasFDerivAt_const u x)).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).smul (hasFDerivAt_const v x))
  rw [diffWithin_selfModel, h.hasFDerivWithinAt.fderivWithin (ud_square x hx)]
  simp

theorem Sweeps.boundedHomotopies {p : Slope} {r : ℝ} {θ : Solder DiskBundle E4}
    {d : DiskBundle → ℝ} {η : ℝ}
    {f : E4 → DiskBundle} {K : Set E4} {D : ℝ} (h : Sweeps p r f K D)
    {dom : Set E4} (sub : K ⊆ dom)
    (hf : SmoothOn ⊤ f dom) (hd : ∀ x, 0 ≤ d x)
    {S : ℝ} (speed : ∀ w ∈ K, ∀ v : E4, ‖v‖ ≤ D →
      ‖θ.pullWithin f dom w v‖ ≤ S)
    (cost : ∀ w ∈ K, d (f w) * S^2 ≤ η) :
    BoundedHomotopies p r θ d η := by
  intro o a b ha hb ha0 hb0
  obtain ⟨u, v, hu, hv, box, start, finish, loop⟩ := h o ha hb ha0 hb0
  have maps := box.mono_right sub
  refine ⟨_, hf.comp (smooth_straight u v).smoothOn maps, start, finish, loop, ?_⟩
  intro x hx
  rw [diffWithin_comp hx (uniqueDiffOnLeaves_selfModel.mpr ud_square)
    ((hf _ (maps hx)).of_le le_top) ((smooth_straight u v).smoothWithin) maps,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    diff_straight u v hx, diff_straight u v hx]
  simp only [zero_smul, add_zero, neg_zero, zero_add, one_smul, neg_smul]

  apply le_trans _ (cost _ (box hx))
  have h₁ := speed _ (box hx) (-u) ((norm_neg u).trans_le hu)
  have h₂ := speed _ (box hx) v hv
  rw [mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₂)) (hd _)

/-- A threshold for pointwise curvature, sufficient that every
endpoint sweep is cheap. -/
theorem end_threshold
    (smooth : ∀ p, SmoothOn ⊤ (endCover p) endDom)
    (cont : ∀ p, ContinuousOn (Solder.pullWithin (endCover p) endDom (DiskBundle.coframe p)) endDom)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ p (d : DiskBundle → ℝ), (∀ x, 0 ≤ d x) → (∀ x, d x ≤ δ) →
      BoundedHomotopies p 1 (DiskBundle.coframe p) d η := by
  let frame := fun p => Solder.pullWithin (endCover p) endDom (DiskBundle.coframe p)
  have hbox (p) : IsCompact (frame p '' endBox) :=
    endBox_compact.image_of_continuousOn ((cont p).mono inter_subset_right)
  obtain ⟨C, hC⟩ := (isCompact_iUnion hbox).exists_bound_of_continuousOn continuousOn_id
  let S := max C 1 * 2
  have hS : 0 < S := by unfold S; positivity
  refine ⟨η / S^2, by positivity, ?_⟩
  intro p d hd hb
  apply (end_sweeps p).boundedHomotopies inter_subset_right (smooth p) hd (S := S)
  · intro w hw v hv
    have h : ‖frame p w‖ ≤ C :=
      hC _ (mem_iUnion.mpr ⟨p, w, hw, rfl⟩)
    exact ((frame p w).le_opNorm v).trans
      (mul_le_mul (h.trans (le_max_left ..)) hv (norm_nonneg _) (by positivity))
  · intro w _
    exact (le_div_iff₀ (pow_pos hS 2)).mp (hb _)

theorem ud_endDom : UniqueDiffOnLeaves endDom := by
  apply uniqueDiffOnLeaves_selfModel.mpr
  apply uniqueDiffOn_convex
  · exact (convex_Icc _ _).linear_preimage (E4.proj 0).toLinearMap
  · refine ⟨E4.mk (1/2) 0 0 0, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (E4.proj 0).continuous.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (by norm_num) (by norm_num))

theorem smooth_endPre : Smooth ⊤ endPre := by
  have coord (i) : Smooth ⊤ (E4.proj i) := smooth_iff.mpr (E4.proj i).contDiff
  refine (coord _).prodMk (smooth_pi.mpr ?_)
  intro i
  fin_cases i
  · exact smooth_coe_circle.comp (coord 1)
  · exact smooth_coe_circle.comp (coord 2)
  · exact smooth_coe_circle.comp (coord 3)

theorem so_endCover (p : Slope)
    (ha : SmoothOn ⊤ (DiskBundle.ann p) (Icc 0 1 ×ˢ univ)) :
    SmoothOn ⊤ (endCover p) endDom :=
  ha.comp smooth_endPre.smoothOn fun _ hx => ⟨hx, trivial⟩

theorem Scale.boundedHomotopies {c C h : ℝ} {M : TangentialFrame} (s : Scale c C h M)
    {θ : Solder DiskBundle E4} {d : DiskBundle → ℝ} {η : ℝ}
    (sm : SmoothOn ⊤ (coreMap M) (tube c))
    (speed : ∀ w ∈ tube c, ∀ v : E4, ‖θ.pull (coreMap M) w v‖ = ‖v‖)
    (hd : ∀ x, 0 ≤ d x)
    (cost : ∀ w ∈ box c C h, d (coreMap M w) * (4*(C*h))^2 ≤ η) :
    BoundedHomotopies .old (c*h/2) θ d η := by
  apply s.sweeps.boundedHomotopies s.box_tube sm hd _ cost
  intro w hw v hv
  rw [Solder.pullWithin, diffWithin_of_mem _ ((tube_isOpen _).mem_nhds (s.box_tube hw))]
  exact (speed w (s.box_tube hw) v).trans_le hv

end

/-!
## End slices and paths
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances

def slice (p : Slope) (r : ℝ) : Tor3 → DiskBundle :=
  DiskBundle.ann p ∘ Prod.mk r

lemma slice_one (p : Slope) :
    slice p 1 = (DiskBundle.tube p).centralSlice := by
  funext y
  rw [Tube.centralSlice, DiskBundle.tube_emb]
  simp [DiskBundle.reverseRadius, slice]

abbrev SmoothAnnulus (p : Slope) : Prop :=
  SmoothOn ⊤ (DiskBundle.ann p) (Icc 0 1 ×ˢ univ)

lemma smooth_slice {p : Slope} (ha : SmoothAnnulus p) {r : ℝ} (hr : r ∈ Icc 0 1) :
    Smooth ⊤ (slice p r) :=
  fun y => ha.comp ((smooth_const.prodMk smooth_id).smoothOn)
    (fun _ _ => ⟨hr, trivial⟩) y (mem_univ _)

/-- Tangential solder restriction along a constant-radius slice. -/
lemma angular
    (f : ℝ × Tor3 → DiskBundle) (s : Set (ℝ × Tor3)) (r : ℝ) (y : Tor3)
    (hf : SmoothWithin ⊤ f s (r, y)) (hm : ∀ y', (r, y') ∈ s)
    (θ : Solder DiskBundle E4) (v : Fin 3 → ℝ) :
    θ.pull (f ∘ Prod.mk r) y v = θ.pullWithin f s (r, y) (0, v) := by
  have hs : Smooth 1 (Prod.mk r : Tor3 → ℝ × Tor3) := smooth_const.prodMk smooth_id
  have hd : diffWithin (Prod.mk r) univ y v = (0, v) := by
    change diff (fun x => (r, id x)) y v = _
    rw [diff_prodMk smoothAt_const smoothAt_id, diff_const, diff_id]
    rfl
  simp only [Solder.pull, Solder.pullWithin, ContinuousLinearMap.comp_apply]
  rw [diffWithin_comp (mem_univ _) uniqueDiffOnLeaves_univ (hf.of_le le_top)
      hs.smoothAt (fun _ _ => hm _), ContinuousLinearMap.comp_apply, hd]
  rfl

lemma angular_slice {p : Slope} (ha : SmoothAnnulus p) {r : ℝ} (hr : r ∈ Ioo 0 1)
    (θ : Solder DiskBundle E4) (y : Tor3) (v : Fin 3 → ℝ) :
    θ.pull (slice p r) y v = θ.pull (DiskBundle.ann p) (r, y) (0, v) :=
  angular _ univ _ _
    ((ha _ ⟨Ioo_subset_Icc_self hr, trivial⟩).smoothAt
      (prod_mem_nhds (Icc_mem_nhds hr.1 hr.2) univ_mem))
    (fun _ => trivial) _ _

lemma angular_tube {p : Slope}
    (ht : SmoothOn ⊤ (DiskBundle.tube p) (DiskBundle.tube p).domain)
    (θ : Solder DiskBundle E4) (y : Tor3) (v : Fin 3 → ℝ) :
    θ.pull (slice p 1) y v =
      θ.pullWithin (DiskBundle.tube p) (DiskBundle.tube p).domain (0, y) (0, v) := by
  rw [slice_one]
  have hm (y' : Tor3) : (0, y') ∈ (DiskBundle.tube p).domain :=
    DiskBundle.mem_tube_domain.mpr ⟨le_refl _, (DiskBundle.tube p).width_pos⟩
  exact angular _ _ _ _ (ht _ (hm y)) hm _ _

lemma short_one (o : Tor3) :
    short o 1 0 = yLoop (Pi.single 1 1) o := by
  funext t i
  fin_cases i <;> simp [short, yLoop_apply]

lemma short_two (o : Tor3) :
    short o 0 1 = yLoop (Pi.single 2 1) o := by
  funext t i
  fin_cases i <;> simp [short, yLoop_apply]

lemma target_one (p : Slope) :
    target p 1 0 = fun t => (DiskBundle.core ∘ CoreTorus.loopA) ((↑(p.nat : ℤ) : ℝ) * t) := by
  funext t
  simp [target, CoreTorus.loopA]

lemma target_two (p : Slope) :
    target p 0 1 = DiskBundle.core ∘ CoreTorus.loopB := by
  funext t
  simp [target, CoreTorus.loopB]

lemma periodicA :
    Function.Periodic (DiskBundle.core ∘ CoreTorus.loopA) 1 := by
  intro t
  simp [CoreTorus.loopA]

end

/-!
## Trails from core to seam

The input for holonomy control is a cheap sweep with a corridor attached to
the sweep's starting slice. Attachment is metric-independent and only
requires matching solder on angular directions.
-/
section

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances
open Monopole

variable {X : MeasuredManifold.{0} E4}

structure Attached (p : Slope) (r : ℝ) (c : TorusAnnulus X)
    (j : DiskBundle → X) (θ : Solder DiskBundle E4) : Prop where
  radius : r ∈ Icc 0 1
  points (y) : j (slice p r y) = c.parametrization (c.innerRadius, y)
  shift (y v) : θ.pull (slice p r) y v =
    SO4.val (DiskBundle.shift p (y 1)) (c.coframe (c.innerRadius, y) (0, v))

def CoreConnection (p : Slope) (o : Orientation X) (b : HybridGeometry X) (R : ℝ)
    (j : DiskBundle → X) (θ : Solder DiskBundle E4) (d : DiskBundle → ℝ) (δ : ℝ) : Prop :=
  ∃ (r : ℝ) (c : TorusAnnulus X),
    c.Valid o b R ∧ Attached p r c j θ ∧ BoundedHomotopies p r θ d δ

theorem attached_old
    (ha : SmoothAnnulus .old)
    {o : Orientation X} {b : HybridGeometry X} {R : ℝ} {c : TorusAnnulus X} (hc : c.Valid o b R)
    {j : DiskBundle → X} {θ : Solder DiskBundle E4} (hj : c.Connects j θ)
    (hr : c.innerRadius ∈ Ioo 0 1) :
    Attached .old c.innerRadius c j θ where
  radius := Ioo_subset_Icc_self hr
  points y :=
    ((hj y).1.eq_of_nhdsWithin
      ⟨⟨le_rfl, by linarith [hc.innerRadius_pos, hc.innerRadius_le]⟩, trivial⟩).symm
  shift y v := by
    rw [angular_slice ha hr, (hj y).2, ContinuousLinearMap.comp_apply,
      DiskBundle.shift, coordinate_identities.rot_old, mul_one, coordinate_identities.val_rot01SO]

theorem attached_end {p : Slope}
    {c : TorusAnnulus X} {t : Tube X Tor3} (hc : c.Matches t)
    (hs : SmoothOn ⊤ (DiskBundle.tube p) (DiskBundle.tube p).domain)
    (hshift : ∀ y v,
      Solder.pullWithin (DiskBundle.tube p) (DiskBundle.tube p).domain (DiskBundle.coframe p) (0, y) (0, v) =
        SO4.val (DiskBundle.shift p (y 1)) (Hexagonal.frameL (0, v)))
    {j : DiskBundle → X} (hm : ∀ y, j ((DiskBundle.tube p).centralSlice y) = t.centralSlice y) :
    Attached p 1 c j (DiskBundle.coframe p) where
  radius := right_mem_Icc.mpr zero_le_one
  points y := by rw [slice_one, hm y, hc.ann y]
  shift y v := by rw [angular_tube hs, hshift, hc.solder]

end

end Yamabe.Localization.Holonomy.CoreEstimates

end

end OAI
