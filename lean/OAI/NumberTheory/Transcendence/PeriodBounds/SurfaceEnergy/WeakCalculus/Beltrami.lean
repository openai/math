module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.CauchyPrimitive
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PlaneOperators
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Liouville

/-!
# Smooth Beltrami solver

The exponential trick (see WeakCalculus notes), using Cauchy. Also calculus
of distortion.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory Topology

open Arcs.Surface Plane
open scoped ContDiff
open Complex

section Iteration

variable {r : ℝ} (hr : 0 < r)
include hr

private def solution (r : ℝ) (u : ℕ → ℂ → ℂ) (z : ℂ) := ∑' n, dip r (u n) z

variable {u : ℕ → ℂ → ℂ}

omit hr in
private lemma majorant_summable {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    {w : ℕ → ℂ → E} (h : ∃ b : ℕ → ℝ, Summable b ∧ ∀ n z, ‖w n z‖ ≤ b n) (z : ℂ) :
    Summable (fun n => w n z) := by
  obtain ⟨_,hb,h⟩ := h
  exact hb.of_norm_bounded (fun n => h n z)

private lemma solution_dq (p : ProbeD) (hu : TameBall r u) :
    Differentiable ℝ (solution r u) ∧
    ∀ z, HasSum (fun n => dq p (dip r (u n)) z) (dq p (solution r u) z) := by
  obtain ⟨b,hb,hb'⟩ := (hu.der plus).dip_bound hr
  obtain ⟨c,hc,hc'⟩ := (hu.der minus).dip_bound hr
  have h (n z) : ‖fderiv ℝ (dip r (u n)) z‖ ≤ b n + c n := by
    rw [norm_op, ← dq, ← dq, dq_dip _ hr (hu.good n), dq_dip _ hr (hu.good n)]
    exact add_le_add (hb' n z) (hc' n z)
  have d (z) : HasFDerivAt (solution r u) (∑' n, fderiv ℝ (dip r (u n)) z) z :=
    hasFDerivAt_tsum (hb.add hc)
      (fun n w => ((dip_smooth hr (hu.good n)).differentiable (by simp) w).hasFDerivAt) h
      (majorant_summable (hu.dip_bound hr) z) z
  refine ⟨fun z => (d z).differentiableAt, fun z => ?_⟩
  rw [dq, (d z).fderiv]
  exact (majorant_summable ⟨_, hb.add hc, h⟩ z).hasSum.mapL p

private lemma solution_smooth (hu : TameBall r u) : ContDiff ℝ ∞ (solution r u) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing u with
  | zero => simpa using (solution_dq hr plus hu).1.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨(solution_dq hr plus hu).1, by simp, fun y => ?_⟩
    change ContDiff _ _ (dq (probeD y) (solution r u))
    convert! ih (hu.der (probeD y)) using 1
    ext1 z
    rw [← ((solution_dq hr (probeD y) hu).2 z).tsum_eq]
    exact tsum_congr fun n => by rw [dq_dip _ hr (hu.good n)]

variable {μ : ℂ → ℂ} {k : ℝ}
    (hμ : BallFn r μ) (hk : k < 1) (hb : ∀ z, ‖μ z‖ ≤ k)
include hμ hk hb

private lemma log_solution :
    ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ (∃ B, ∀ z, ‖ψ z‖ ≤ B) ∧
      dq minus ψ = μ * dq plus ψ + dq plus μ := by
  let u : ℕ → ℂ → ℂ := Nat.rec (dq plus μ) (fun _ f => μ * beat r f)
  have hu n : BallFn r (u n) := by
    induction n with
    | zero => exact hμ.der _
    | succ n ih => exact hμ.mul (beat_smooth hr ih)
  have tame : TameBall r u :=
    ⟨hu, fun _ => Tame.recurrence hk hr hμ hb hu tame_zero fun n => (add_zero _).symm⟩
  obtain ⟨b,hb',h⟩ := tame.dip_bound hr
  refine ⟨solution r u, solution_smooth hr tame, ⟨_, fun z =>
    tsum_of_norm_bounded hb'.hasSum (fun n => h n z)⟩, ?_⟩
  ext1 z
  have plusSum : HasSum (fun n => u (n+1) z) (μ z * dq plus (solution r u) z) :=
    ((solution_dq hr plus tame).2 z).mul_left _
  have minusSum := (solution_dq hr minus tame).2 z
  simp_rw [fun n => minus_dip hr (hu n)] at minusSum
  change _ = μ z * dq plus (solution r u) z + u 0 z
  simpa using minusSum.unique ((hasSum_nat_add_iff (f := fun n => u n z) 1).mp plusSum)

private lemma exp_solution :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ (∃ B, ∀ z, ‖g z‖ ≤ B) ∧
      (∀ z, g z ≠ 0) ∧ dq minus g = dq plus (μ * g) := by
  obtain ⟨ψ,hs,⟨B,hB⟩,eq⟩ := log_solution hr hμ hk hb
  let g := fun z => exp (ψ z)
  have hg : ContDiff ℝ ∞ g := hs.cexp
  refine ⟨g,hg,⟨Real.exp B, fun z => ?_⟩, fun z => exp_ne_zero _, ?_⟩
  · simp only [g, norm_exp]
    exact Real.exp_le_exp.mpr ((re_le_norm _).trans (hB z))
  · have h (p : ProbeD) : dq p g = g * dq p ψ := by
      ext1 z
      rw [dq, ((hs.differentiable (by simp) z).hasFDerivAt.cexp).fderiv, map_smul]
      rfl
    rw [h, dq_mul _ hμ.smooth hg, h, eq]
    ring

private lemma plane_equation :
    ∃ (w : ℂ → ℂ) (a : ℂ), ContDiff ℝ ∞ w ∧ (∃ B, ∀ z, ‖w z‖ ≤ B) ∧
      a ≠ 0 ∧ ∀ z, a + dq plus w z ≠ 0 ∧
        dq minus w z = μ z * (a + dq plus w z) := by
  obtain ⟨g,hg,⟨B,hB⟩,hn,eq⟩ := exp_solution hr hμ hk hb
  have hf := hμ.mul hg
  let w := dip r (μ*g)
  have hw : ContDiff ℝ ∞ w := dip_smooth hr hf
  have hm : dq minus w = μ * g := minus_dip hr hf
  have holo : Differentiable ℂ (g - dq plus w) := by
    have s := smooth_dq plus hw
    exact fun z => dq_holo ((hg.sub s).differentiable (by simp) z) (by
      rw [dq_sub _ hg s, eq, dq_comm_plus _ hw, hm, sub_self]; rfl)
  let a := (g - dq plus w) 0
  have link (z) : a + dq plus w z = g z := by
    apply Eq.symm
    rw [← sub_eq_iff_eq_add]
    refine holo.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr ?_) z 0
    obtain ⟨D,hD⟩ := dip_bound hr (hf.der plus)
    rw [← dq_dip plus hr hf] at hD
    refine ⟨B+D, ?_⟩
    rintro _ ⟨y,rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hB y) (hD y))
  refine ⟨w, a, hw, dip_bound hr hf, fun e => ?_, fun z => by rw [link, hm]; exact ⟨hn z,rfl⟩⟩
  have g_eq : beat r (μ*g) = g := funext fun z => by simpa only [beat,e,zero_add] using link z
  have h := charge_beat hr hf
  rw [g_eq] at h
  exact (mul_lt_of_lt_one_left (charge_pos hg hr hn) hk).not_ge (h.trans (charge_mul hg hb))

end Iteration

/-! ## Distortion algebra -/

structure Stretch (K : ℝ) (A : Op) : Prop where
  ne : A.det ≠ 0
  le : ‖A‖^2 ≤ K * |A.det|

structure Warm (K : ℝ) (A : Op) : Prop where
  pos : 0 < A.det
  le : ‖A‖^2 ≤ K * A.det

/-- Same up to rotation & scaling. -/
@[expose] def Tint (A B : Op) : Prop := ∃ a : ℂ, a ≠ 0 ∧ B = a • A

variable {A B C : Op} {K J : ℝ}

lemma Stretch.one_le (h : Stretch K A) : 1 ≤ K :=
  le_of_mul_le_mul_right (by rw [one_mul]; exact (Op.abs_det_le _).trans h.le)
    (abs_pos.mpr h.ne)

lemma Stretch.mono (h : Stretch K A) (hj : K ≤ J) : Stretch J A :=
  ⟨h.ne, h.le.trans (by gcongr)⟩

lemma Stretch.mul (h : Stretch K A) (g : Stretch J B) : Stretch (K * J) (A * B) := by
  refine ⟨by rw [Op.det_mul]; exact mul_ne_zero h.ne g.ne, ?_⟩
  calc ‖A * B‖ ^ 2
    _ ≤ (‖A‖ * ‖B‖)^2 := by gcongr; exact norm_mul_le ..
    _ ≤ (K * |A.det|) * (J * |B.det|) := by
      rw [mul_pow]; exact mul_le_mul h.le g.le (by positivity) ((sq_nonneg _).trans h.le)
    _ = _ := by rw [Op.det_mul, abs_mul]; ring

lemma Stretch.inv (h : Stretch K A) : Stretch K A.inverse := by
  refine ⟨by rw [Op.det_inverse]; exact inv_ne_zero h.ne, ?_⟩
  rw [Op.det_inverse, abs_inv, ← mul_le_mul_iff_left₀ (abs_pos.mpr h.ne),
    Op.norm_inverse_sq, inv_mul_cancel_right₀ (abs_ne_zero.mpr h.ne),
    div_le_iff₀ (abs_pos.mpr h.ne)]
  exact h.le

lemma Stretch.congr (h : Stretch K A) (eq : ∀ v : ℂ, ‖B v‖ = ‖A v‖) : Stretch K B := by
  refine ⟨abs_ne_zero.mp ((Op.abs_det_eq eq).symm ▸ abs_ne_zero.mpr h.ne), ?_⟩
  rw [Op.abs_det_eq eq]
  refine le_trans ?_ h.le
  gcongr
  exact B.opNorm_le_bound (norm_nonneg _) fun v => by rw [eq]; exact A.le_opNorm _

lemma Warm.stretch (h : Warm K A) : Stretch K A :=
  ⟨h.pos.ne', by rw [abs_of_pos h.pos]; exact h.le⟩

lemma Stretch.warm (h : Stretch K A) (hp : 0 < A.det) : Warm K A :=
  ⟨hp, by simpa only [abs_of_pos hp] using h.le⟩

lemma Warm.inv (h : Warm K A) : Warm K A.inverse :=
  h.stretch.inv.warm (by rw [Op.det_inverse]; exact inv_pos.mpr h.pos)

lemma Warm.one : Warm 1 1 := by
  exact ⟨by rw [Op.det_one]; norm_num, by rw [Op.det_one,norm_one]; norm_num⟩

lemma tint_iff : Tint A B ↔ ∃ a : ℂ, a ≠ 0 ∧ ∀ v, B v = a * A v :=
  ⟨fun ⟨a,h,e⟩ => ⟨a,h,fun _ => by rw [e]; rfl⟩,
    fun ⟨a,h,e⟩ => ⟨a,h,ContinuousLinearMap.ext e⟩⟩

lemma Tint.refl (A) : Tint A A := ⟨1,one_ne_zero,(one_smul ..).symm⟩

lemma Tint.symm (h : Tint A B) : Tint B A := by
  obtain ⟨a,h,rfl⟩ := h
  exact ⟨_,inv_ne_zero h,(inv_smul_smul₀ h _).symm⟩

lemma Tint.trans (h : Tint A B) (g : Tint B C) : Tint A C := by
  obtain ⟨a,h,rfl⟩ := h
  obtain ⟨b,g,rfl⟩ := g
  exact ⟨_,mul_ne_zero g h,smul_smul ..⟩

lemma Tint.mul_right (h : Tint A B) (X) : Tint (A * X) (B * X) := by
  obtain ⟨a,h,rfl⟩ := h
  exact ⟨_, h, rfl⟩

lemma det_smul (a : ℂ) (A : Op) : (a • A).det = ‖a‖^2 * A.det := by
  rw [Plane.det, Plane.det, map_smul, map_smul, norm_smul, norm_smul]; ring

lemma Warm.of_tint (h : Warm K A) (t : Tint A B) : Warm K B := by
  obtain ⟨a, ha, rfl⟩ := t
  refine ⟨by rw [det_smul]; exact mul_pos (by positivity) h.pos, ?_⟩
  rw [det_smul, norm_smul, mul_pow, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left h.le (sq_nonneg _)

/-- Beltrami coefficient. -/
@[expose] def tint (A : Op) : ℂ := minus A / plus A

@[expose] def hue (K : ℝ) : ℝ := (K - 1) / (K + 1)

lemma hue_mem (hK : 1 ≤ K) : hue K ∈ Ico (0 : ℝ) 1 := by
  exact ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

lemma Tint.tint_eq (t : Tint A B) : tint A = tint B := by
  obtain ⟨a, ha, rfl⟩ := t
  rw [tint, tint, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ ha]

lemma plus_pos (h : 0 < A.det) : 0 < ‖plus A‖ := by
  rw [Plane.det, sq_sub_sq, ← norm_op] at h
  linarith [pos_of_mul_pos_right h (norm_nonneg _), norm_nonneg (minus A)]

lemma plus_ne (h : 0 < A.det) : plus A ≠ 0 :=
  norm_pos_iff.mp (plus_pos h)

lemma tint_smooth (h : 0 < A.det) : ContDiffAt ℝ ∞ tint A :=
  (minus.contDiff.contDiffAt.div (n := ∞) plus.contDiff.contDiffAt (plus_ne h)).restrict_scalars ℝ

private lemma le_iff (h : 0 < A.det) (hK : 1 ≤ K) :
    ‖A‖^2 ≤ K * A.det ↔ ‖tint A‖ ≤ hue K := by
  rw [tint, hue, norm_div, div_le_div_iff₀ (plus_pos h) (by linarith),
    Plane.det, sq_sub_sq, ← norm_op, sq, mul_left_comm K,
    mul_le_mul_iff_right₀ (Op.norm_pos h.ne'), norm_op]
  constructor <;> intro <;> linarith

lemma Warm.tint_le (h : Warm K A) : ‖tint A‖ ≤ hue K :=
  (le_iff h.pos h.stretch.one_le).mp h.le

lemma warm_of_tint (hK : 1 ≤ K) (h : ‖tint A‖ ≤ hue K) (hp : plus A ≠ 0) :
    Warm K A := by
  have hb := lt_of_le_of_lt h (hue_mem hK).2
  rw [tint, norm_div, div_lt_one (norm_pos_iff.mpr hp)] at hb
  have ha : 0 < A.det := by
    rw [Plane.det, sub_pos]; exact pow_lt_pow_left₀ hb (norm_nonneg _) (by decide)
  exact ⟨ha, (le_iff ha hK).mpr h⟩

lemma tint_eq (ha : 0 < A.det) (hb : 0 < B.det) (eq : tint A = tint B) : Tint A B := by
  refine tint_iff.mpr ⟨_, div_ne_zero (plus_ne hb) (plus_ne ha), fun v => ?_⟩
  have hA := plus_ne ha
  have hB := plus_ne hb
  rw [tint, tint, div_eq_div_iff hA hB] at eq
  rw [Plane.split A, Plane.split B]
  field_simp
  linear_combination -(starRingEnd ℂ v) * eq

lemma Warm.round (ha : Warm 1 A) : Tint 1 A :=
  tint_eq Warm.one.pos ha.pos ((show tint (1:Op) = 0 by
    rw [tint, show (1:Op) = .id ℝ ℂ from rfl, id_pair.2, zero_div]).trans
      (norm_le_zero_iff.mp (by simpa [hue] using ha.tint_le)).symm)

lemma tint_of_similar (hs : 0 < A.det * B.det) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : ℂ, ‖B v‖ = c * ‖A v‖) : Tint A B := by
  have a := (mul_ne_zero_iff.mp hs.ne').1
  have eq (v : ℂ) : ‖(B * A.inverse) v‖ = ‖((c : ℂ) • (1:Op)) v‖ := by
    change ‖B (A.inverse v)‖ = ‖(c:ℂ) * v‖
    rw [h, (Op.isInvertible a).self_apply_inverse, norm_mul, norm_real,
      Real.norm_of_nonneg hc.le]
  have pos : 0 < (B * A.inverse).det := by
    rw [Op.det_mul, Op.det_inverse, ← div_eq_mul_inv, div_pos_iff, ← mul_pos_iff, mul_comm]
    exact hs
  have w : Warm 1 ((c : ℂ) • (1:Op)) :=
    Warm.one.of_tint ⟨_, ofReal_ne_zero.mpr hc.ne', rfl⟩
  have t := ((w.stretch.congr eq).warm pos).round.mul_right A
  simpa only [one_mul, mul_assoc, Op.inverse_mul_self a, mul_one] using t

variable {f : ℂ → ℂ} {z : ℂ}

lemma Tint.holo (h : Tint 1 (fderiv ℝ f z)) (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℂ f z := by
  obtain ⟨a, -, e⟩ := h
  exact dq_holo hf (by rw [dq, e, map_smul,
    show (1:Op) = .id ℝ ℂ from rfl, id_pair.2, smul_zero])

lemma tint_holo (hf : DifferentiableAt ℂ f z) (hne : deriv f z ≠ 0) :
    Tint 1 (fderiv ℝ f z) :=
  tint_iff.mpr ⟨_, hne, fun v => by
    rw [(hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv, mul_comm]
    rfl⟩

/-! ## Global smooth solution -/

-- As in the criterion for finite étale covers, homeo; here just a single covering.
private lemma proper_homeo (hp : IsProperMap f) (hl : IsLocalHomeomorph f) :
    IsHomeomorph f := by
  have h := (Curves.FinCovering.of_proper hp hl).covering
  obtain ⟨b, ⟨eb, fb⟩, -⟩ := h.existsUnique_continuousMap_lifts
    (ContinuousMap.id ℂ) (f 0) 0 rfl
  have bf : b ∘ f = id :=
    h.eq_of_comp_eq (b.continuous.comp hp.continuous) continuous_id
      (funext fun v => congrFun fb (f v)) 0 eb
  exact Homeomorph.isHomeomorph (X := ℂ) (Y := ℂ)
    ⟨⟨f, b, congrFun bf, congrFun fb⟩, hp.continuous, b.continuous⟩

theorem solvent (hK : 1 ≤ K) {μ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hμ : BallFn r μ) (hb : ∀ z, ‖μ z‖ ≤ hue K) :
    ∃ φ : ℂ ≃ₜ ℂ, φ 0 = 0 ∧ φ 1 = 1 ∧ ContDiff ℝ ∞ φ ∧
      (∀ z, Warm K (fderiv ℝ φ z)) ∧ ∀ z, tint (fderiv ℝ φ z) = μ z := by
  obtain ⟨w,a,hw,⟨B,hB⟩,ha,h⟩ := plane_equation hr hμ (hue_mem hK).2 hb
  let g z := a * z + w z
  have sg : ContDiff ℝ ∞ g := (contDiff_const.mul contDiff_id).add hw
  have deriv (z) : Warm K (fderiv ℝ g z) ∧ tint (fderiv ℝ g z) = μ z := by
    have D : HasFDerivAt g (a • (1:Op) + fderiv ℝ w z) z :=
      (a • (1:Op)).hasFDerivAt.add (hw.differentiable (by simp) z).hasFDerivAt
    have p : plus (fderiv ℝ g z) = a + dq plus w z := by
      rw [D.fderiv,map_add,map_smul, show plus 1 = 1 from id_pair.1, smul_eq_mul, mul_one]
      rfl
    have c : tint (fderiv ℝ g z) = μ z := by
      rw [tint, p, div_eq_iff (h z).1, D.fderiv, map_add, map_smul,
        show minus 1 = 0 from id_pair.2, smul_zero, zero_add]
      exact (h z).2
    exact ⟨warm_of_tint hK (c.symm ▸ hb z) (by rw [p]; exact (h z).1), c⟩
  have hg : IsHomeomorph g := by
    apply proper_homeo
    · refine isProperMap_iff_tendsto_cocompact.mpr ⟨sg.continuous, ?_⟩
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded, tendsto_atTop]
      intro b
      filter_upwards [tendsto_norm_cobounded_atTop.eventually
        (eventually_ge_atTop ((b+B) / ‖a‖))] with z hz
      have he := norm_sub_le (g z) (w z)
      rw [show g z - w z = a * z by simp [g], norm_mul] at he
      linarith [(div_le_iff₀' (norm_pos_iff.mpr ha)).mp hz, hB z]
    · intro z
      obtain ⟨e,he⟩ := Op.isInvertible (deriv z).1.pos.ne'
      have d := (sg.differentiable (by simp) z).hasFDerivAt
      rw [← he] at d
      exact ⟨_, sg.contDiffAt.mem_toOpenPartialHomeomorph_source d (by simp), rfl⟩
  let c := (g 1 - g 0)⁻¹
  have ne := sub_ne_zero.mpr (hg.injective.ne one_ne_zero)
  let φ := ((hg.homeomorph g).trans (Homeomorph.subRight (g 0))).trans
    (Homeomorph.mulLeft₀ c (inv_ne_zero ne))
  have link z : Tint (fderiv ℝ g z) (fderiv ℝ φ z) :=
    ⟨_, inv_ne_zero ne,
      (((sg.differentiable (by simp) z).hasFDerivAt.sub_const _).const_smul c).fderiv⟩
  refine ⟨φ, show c * (g 0 - g 0) = 0 from by simp, inv_mul_cancel₀ ne,
    contDiff_const.mul (sg.sub contDiff_const),
    fun z => (deriv z).1.of_tint (link z), fun z => ?_⟩
  rw [← (link z).tint_eq, (deriv z).2]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
