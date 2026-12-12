module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Schwarz
public import OAI.NumberTheory.Transcendence.IteratedPeriods.NormalFrameJets
public import OAI.NumberTheory.Transcendence.Shared.Matrix.ShiftMore
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.HalfPlane
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedDiskJetEstimates
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VChart
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Star
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Filter Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.H.VHS Topology
open scoped Matrix.Norms.Frobenius

variable {n : Type} [DecidableEq n] [Fintype n]

variable {p : n → ℤ} {g h : Gauge n} {z : ℂ}

/-- A homogeneous projection as a continuous linear map. -/
def part (p : n → ℤ) (k : ℤ) : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap
    { toFun := shiftPart p p k
      map_add' := fun _ _ => shiftPart_add ..
      map_smul' := fun _ _ => shiftPart_smul .. }

omit [DecidableEq n] [Fintype n] in
lemma single {k : ℤ} {A : Mat n} (ha : ShiftHomog p p k A) (j : ℤ) :
    shiftPart p p j A = if j = k then A else 0 := by
  split
  · subst k
    exact ha.part_eq
  · ext i l
    rw [shiftPart_apply, Matrix.zero_apply]
    split
    · apply ha
      omega
    · rfl

omit [DecidableEq n] [Fintype n] in
lemma reflected {k : ℤ} {A : Mat n} (ha : ShiftHomog p p k A) :
    ShiftHomog p p (-k) (star A) := by
  intro i j hij
  change star (A j i) = _
  rw [ha (by omega), star_zero]

lemma prodD {F G : ℂ → Mat n} (hf : DifferentiableAt ℝ F z)
    (hg : DifferentiableAt ℝ G z) (v : ℂ) :
    fderiv ℝ (fun x => F x * G x) z v =
      F z * fderiv ℝ G z v + fderiv ℝ F z v * G z := by
  exact congrArg (fun L : ℂ →L[ℝ] Mat n => L v) (fderiv_fun_mul' hf hg)

lemma diffInv (dg : DifferentiableAt ℝ (fun x => (g x).val) z) :
    DifferentiableAt ℝ (fun x => (g x)⁻¹.val) z := by
  simp_rw [← Ring.inverse_unit]
  exact (hasFDerivAt_ringInverse (g z)).differentiableAt.comp z dg

open OAI.NumberTheory.Transcendence.IteratedPeriods (HodgeDegreeReversed DiskFrameJetBounds)

omit [DecidableEq n] in
private lemma opp (p : n → ℤ) : ∃ d, HodgeDegreeReversed p d := by
  obtain ⟨m, hm⟩ := (Set.finite_range p).bddAbove
  exact ⟨fun i => (m - p i).toNat, m, fun i => by
    have : p i ≤ m := hm (Set.mem_range_self i)
    dsimp only
    omega⟩

variable {B : Pairing n} {F : ℂ → Filtration n}

/-- Changing between gauges matching at a point only adds a
skew-Hermitian degree zero term at the point. -/
lemma gauge_compare [DiskFrameJetBounds]
    (hg : Ortho B F p g z) (hh : Ortho B F p h z) (e : h z = g z)
    (v : ℂ) :
    ∃ A : Mat n, ShiftHomog p p 0 A ∧ star A = -A ∧
      flat h z v = flat g z v + A := by
  let u (x : ℂ) : Mat n := ((g x)⁻¹ * h x).val
  have u0 : u z = 1 := by simp [u, e]
  have phase : ∀ᶠ x in 𝓝 z, part p 0 (u x) = u x ∧ star (u x) * u x = 1 := by
    obtain ⟨d, hd⟩ := opp p
    filter_upwards [hg.frames, hh.frames] with x gx hx
    obtain ⟨a,b⟩ := (DiskFrameJetBounds.phase hd gx).mp hx
    refine ⟨ShiftHomog.part_eq ?_,b⟩
    obtain ⟨m, hm⟩ := hd
    intro i j hij
    exact a (by
      have := hm i
      have := hm j
      dsimp only
      omega)
  have dg := hg.smooth.differentiableAt (by decide)
  have du : DifferentiableAt ℝ u z :=
    (diffInv dg).mul (hh.smooth.differentiableAt (by decide))
  refine ⟨fderiv ℝ u z v, ?_, ?_, ?_⟩
  · have pc : (part p 0) ∘ u =ᶠ[𝓝 z] u := phase.mono fun _ a => a.1
    have dp := congrArg (fun L : ℂ →L[ℝ] Mat n => L v)
      (((part p 0).hasFDerivAt.comp z du.hasFDerivAt).fderiv.symm.trans pc.fderiv_eq)
    change part p 0 (fderiv ℝ u z v) = fderiv ℝ u z v at dp
    rw [← dp]
    exact shiftHomog_shiftPart
  · have pc : (fun x => star (u x) * u x) =ᶠ[𝓝 z] (fun _ => 1) := phase.mono fun _ a => a.2
    have dp := prodD du.star du v
    erw [pc.fderiv_eq, fderiv_star (𝕜 := ℝ) (f := u), fderiv_const] at dp
    change 0 = star (u z) * _ + star (fderiv ℝ u z v) * _ at dp
    rw [u0, star_one, one_mul, mul_one] at dp
    exact neg_eq_of_add_eq_zero_right dp.symm |>.symm
  · have prod : (fun x => (g x).val * u x) = (fun x => (h x).val) :=
      funext fun x => congrArg Units.val (mul_inv_cancel_left _ _)
    rw [flat, ← prod, prodD dg du, u0, mul_one,
      mul_add, ← mul_assoc, e, Units.inv_mul, one_mul, add_comm]
    rfl

open OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedDisk

/-- Normal gauge with connection purely off-diagonal at the point. -/
structure Normal (B : Pairing n) (F : ℂ → Filtration n)
    (p : n → ℤ) (g : Gauge n) (z : ℂ) (M : Mat n) : Prop
    extends Ortho B F p g z where
  shift : ShiftHomog p p (-1) M
  eq (v) : flat g z v = v • M + star (v • M)

lemma disk_normal [DiskFrameJetBounds] (p : n → ℤ) :
    ∃ C > 0, ∀ {B : Pairing n} {F} (_ : Disk B F) {S : GL n ℂ}
      (_ : IteratedPeriods.PolarizedFlagFrame B (F 0) p S.val), ∃ g M, g 0 = S ∧ Normal B F p g 0 M ∧ ‖M‖^2 ≤ C := by
  obtain ⟨_, -, C, c, h⟩ := DiskFrameJetBounds.disk p
  refine ⟨C,c,?_⟩
  intro B F hf S hs
  obtain ⟨d, hd⟩ := opp p
  obtain ⟨M, a, b, j⟩ := (h hf hs).2 d hd
  obtain ⟨g, f, u⟩ := IteratedPeriods.NormalFrameJet.hasExponentialJet_iff.mp j
  have e : g 0 = S := Units.ext (by simpa [OAI.NumberTheory.Transcendence.IteratedPeriods.NormalFrameJet.exponential_zero] using u.value)
  refine ⟨g, M, e, ⟨⟨?_,u.left⟩, ?_, ?_⟩, b⟩
  · simpa using f
  · obtain ⟨m,hm⟩ := hd
    intro i k a'
    exact a (by
      have := hm i
      have := hm k
      dsimp only
      omega)
  · intro v
    erw [flat, e, u.first, prodD (differentiableAt_const _)
       ((OAI.NumberTheory.Transcendence.IteratedPeriods.NormalFrameJet.exponential_contDiffAt _).differentiableAt (by decide)), OAI.NumberTheory.Transcendence.IteratedPeriods.NormalFrameJet.fderiv_exponential, fderiv_const,
       _root_.zero_apply, zero_mul, add_zero,
       ← mul_assoc, Units.inv_mul, one_mul, OAI.NumberTheory.Transcendence.IteratedPeriods.NormalFrameJet.generator_apply]

variable {M : Mat n}

lemma Normal.head (q : Normal B F p g z M) (v : ℂ) :
    SchwarzBounds.head p g z v = 0 := by
  rw [SchwarzBounds.head, q.eq, shiftPart_add, single (q.shift.smul v),
    single (reflected (q.shift.smul v))]
  norm_num

lemma Normal.compare [DiskFrameJetBounds]
    (q : Normal B F p g z M) (r : Ortho B F p h z) (e : h z = g z) (v : ℂ) :
    theta p h z v = v • M ∧ star (SchwarzBounds.head p h z v) = -SchwarzBounds.head p h z v ∧
      flat h z v = SchwarzBounds.head p h z v + psi p h z v := by
  obtain ⟨A,a,b,c⟩ := gauge_compare q.toOrtho r e v
  have t : theta p h z v = v • M := by
    rw [theta, c, q.eq, shiftPart_add, shiftPart_add, single a,
      single (q.shift.smul v), single (reflected (q.shift.smul v))]
    norm_num
  have d : SchwarzBounds.head p h z v = A := by
    rw [SchwarzBounds.head, c, shiftPart_add, ← SchwarzBounds.head, q.head, a.part_eq, zero_add]
  refine ⟨t, by rw [d,b], ?_⟩
  rw [d,c,q.eq,psi,t,add_comm]

lemma coarse [DiskFrameJetBounds] (p : n → ℤ) :
    ∃ C > (0:ℝ), ∀ {B : Pairing n} {F} (_ : Disk B F) {g} (_ : Ortho B F p g 0),
      ∀ v, ‖theta p g 0 v‖ + ‖psi p g 0 v‖ ≤ C * (2 * ‖v‖) := by
  obtain ⟨C,c,h⟩ := disk_normal p
  refine ⟨2 * √C, by positivity, ?_⟩
  intro B F hf g hg v
  obtain ⟨_,M,e,a,b⟩ := h hf hg.frames.self_of_nhds
  rw [psi,(a.compare hg e.symm v).1]
  refine (add_le_add le_rfl (norm_add_le _ _)).trans ?_
  rw [norm_star, norm_smul]
  have : ‖v‖ * ‖M‖ ≤ ‖v‖ * √C :=
    mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le b) (norm_nonneg _)
  nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg M)]

variable {φ : ℂ → ℂ}

lemma Disk.regular (d : Disk B F) (small : ‖z‖ < 1) : Regular B F z :=
  (continuous_norm.continuousAt.eventually (gt_mem_nhds small)).mono d

lemma Disk.pull (d : Disk B F) (h : DiskMap φ) : Disk B (F ∘ φ) :=
  fun _ hw =>
    let a := d _ (h _ hw).1
    ⟨a.1, a.2.comp (h _ hw).2⟩

lemma Ortho.pull (hg : Ortho B F p g (φ z)) (h : AnalyticAt ℂ φ z) :
    Ortho B (F ∘ φ) p (g ∘ φ) z :=
  hg.comp_at h

lemma Ortho.flat_pull (hg : Ortho B F p g (φ z)) (h : AnalyticAt ℂ φ z) (v : ℂ) :
    flat (g ∘ φ) z v = flat g (φ z) (v * deriv φ z) :=
  hg.flat_comp_at h v

lemma Normal.pull (q : Normal B F p g (φ z) M) (h : AnalyticAt ℂ φ z) :
    Normal B (F ∘ φ) p (g ∘ φ) z (deriv φ z • M) :=
  ⟨q.toOrtho.pull h, q.shift.smul _, fun v => by rw [q.toOrtho.flat_pull h, q.eq, mul_smul]⟩

lemma Regular.normal [DiskFrameJetBounds] (r : Regular B F z)
    {S : GL n ℂ} (hf : IteratedPeriods.PolarizedFlagFrame B (F z) p S.val) :
    ∃ g M, g z = S ∧ Normal B F p g z M := by
  obtain ⟨a, pos, ha⟩ := Metric.eventually_nhds_iff.mp r
  let f (w : ℂ) := z + w * a
  let q (w : ℂ) := (w - z) / a
  have d : Disk B (F ∘ f) := by
    intro w hw
    have h := ha (y := f w) (by
      simp only [f, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]
      exact mul_lt_of_lt_one_left pos hw)
    exact ⟨h.1, h.2.comp (by unfold f; fun_prop)⟩
  have hf' : IteratedPeriods.PolarizedFlagFrame B ((F ∘ f) 0) p S.val := by simpa [f]
  obtain ⟨_, -, ex⟩ := disk_normal p
  obtain ⟨g, M, e, normal, -⟩ := ex d hf'
  have qz : q z = 0 := by simp [q]
  rw [← qz] at normal e
  refine ⟨g ∘ q, deriv q z • M, e, ?_⟩
  have iq : (F ∘ f) ∘ q = F := by
    ext w : 1
    have n : (a:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    dsimp only [Function.comp_apply, q, f]
    rw [div_mul_cancel₀ _ n]
    simp
  exact iq ▸ normal.pull (by unfold q; fun_prop)

lemma Regular.split [DiskFrameJetBounds] (r : Regular B F z) (hg : Ortho B F p g z) :
    Split p g z := by
  obtain ⟨_, M, e, n⟩ := r.normal hg.frames.self_of_nhds
  have a := n.compare hg e.symm
  exact ⟨fun v => (a v).2.1, fun v => by rw [(a v).1,(a 1).1,one_smul], fun v => (a v).2.2⟩

lemma Ortho.eventually (hg : Ortho B F p g z) :
    ∀ᶠ w in 𝓝 z, Ortho B F p g w := by
  filter_upwards [hg.frames.eventually_nhds, hg.smooth.eventually (by decide)] with _ f d
  exact ⟨f,d⟩

/-! ## Curvature formulas -/

namespace Ortho

variable (hg : Ortho B F p g z)
include hg

private lemma dd :
    DifferentiableAt ℝ (fderiv ℝ (fun x => (g x).val)) z :=
  (hg.smooth.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)

lemma flat_diff (v : ℂ) : DifferentiableAt ℝ (flat g · v) z :=
  (diffInv (hg.smooth.differentiableAt (by decide))).mul (hg.dd.clm_apply (differentiableAt_const v))

lemma twice (v w : ℂ) :
    fderiv ℝ (fderiv ℝ (fun x => (g x).val)) z v w =
      (g z).val * (fderiv ℝ (flat g · w) z v + flat g z v * flat g z w) := by
  have e (x v) : (g x).val * flat g x v = fderiv ℝ (fun x => (g x).val) x v := by
    rw [flat, ← mul_assoc, Units.mul_inv, one_mul]
  have d := prodD (hg.smooth.differentiableAt (by decide)) (hg.flat_diff w) v
  simp_rw [e] at d
  erw [fderiv_clm_apply hg.dd (differentiableAt_const w), fderiv_const,
    ContinuousLinearMap.comp_zero, zero_add] at d
  rw [mul_add, ← mul_assoc, e]
  exact d

lemma flat_curv (v w : ℂ) : curv (flat g) z v w = 0 := by
  have s := hg.smooth.isSymmSndFDerivAt (by simp) v w
  erw [hg.twice, hg.twice] at s
  have a := (g z).isUnit.mul_right_inj.mp s
  unfold curv wedge extD
  rwa [sub_add_sub_comm, sub_eq_zero]

lemma part_extD (k : ℤ) (v w : ℂ) :
    part p k (extD (flat g) z v w) =
      extD (fun x u => part p k (flat g x u)) z v w := by
  have d (v w : ℂ) :
      part p k (fderiv ℝ (flat g · w) z v) =
        fderiv ℝ (fun x => part p k (flat g x w)) z v :=
    congrArg (fun L : ℂ →L[ℝ] Mat n => L v)
      ((part p k).hasFDerivAt.comp z (hg.flat_diff w).hasFDerivAt).fderiv.symm
  rw [extD, map_sub, d, d]
  rfl

end Ortho

lemma Split.multiply (s : Split p g z) (v w : ℂ) :
    let a := head p g z
    let b := theta p g z
    let c := starOne (theta p g) z
    let M := flat g z v * flat g z w
    part p (-1) M = a v * b w + b v * a w ∧
      part p 0 M = a v * a w + b v * c w + c v * b w := by
  intro a b c
  have e (u) : flat g z u = a u + (b u + c u) := s.decomp u
  have A (u) : ShiftHomog p p 0 (a u) := shiftHomog_shiftPart
  have B (u) : ShiftHomog p p (-1) (b u) := shiftHomog_shiftPart
  have C (u) : ShiftHomog p p 1 (c u) := reflected (B u)
  have r {X Y : Mat n} {k l : ℤ} (hx : ShiftHomog p p k X)
      (hy : ShiftHomog p p l Y) (j) :
      part p j (X * Y) = if j = k+l then X*Y else 0 := single (hx.mul hy) _
  simp only [e, add_mul, mul_add, map_add,
    r (A v) (A w), r (A v) (B w), r (A v) (C w),
    r (B v) (A w), r (B v) (B w), r (B v) (C w),
    r (C v) (A w), r (C v) (B w), r (C v) (C w)]
  norm_num
  constructor <;> abel

lemma Regular.harmonic [DiskFrameJetBounds] (r : Regular B F z) (hg : Ortho B F p g z) :
    Harmonic p g z := by
  have s := r.split hg
  refine ⟨s, fun v => (part p (-1)).differentiableAt.comp _ (hg.flat_diff v),
    fun v => (part p 0).differentiableAt.comp _ (hg.flat_diff v), ?_, ?_⟩
  · intro v w
    have e := congrArg (part p (-1)) (hg.flat_curv v w)
    rw [curv, wedge, map_add, map_sub, map_zero, hg.part_extD,
      (s.multiply v w).1, (s.multiply w v).1, add_sub_add_comm] at e
    exact e
  · intro v w
    have e := congrArg (part p 0) (hg.flat_curv v w)
    rw [curv, wedge, map_add, map_sub, map_zero, hg.part_extD,
      (s.multiply v w).2, (s.multiply w v).2, add_sub_add_comm, add_sub_add_comm,
      add_assoc (_ - _) (_ - _), ← add_assoc] at e
    exact eq_neg_of_add_eq_zero_left e

/-! ## Uniformity in Hodge indices
Compress to finitely many patterns without changing the connection. -/

private def shape (p : n → ℤ) :=
  ((fun i => Even (p i)), (fun i j => p i < p j), (fun i j => p i - p j = -1))

omit [DecidableEq n] in
private theorem knots {q : n → ℤ} (h : shape p = shape q) (s : ℤ) :
    ∃ t, (∀ i, p i < t ↔ q i < s) ∧
      ∀ i, q i < s - 1 → p i < t - 1 := by
  let W := Finset.univ.filter fun i => s ≤ q i
  by_cases w : W.Nonempty
  · obtain ⟨j, jW, jm⟩ := Finset.exists_min_image W q w
    have js : s ≤ q j := (Finset.mem_filter.mp jW).2
    have l (i) : (p i < p j) = (q i < q j) := congr(($h).2.1 i j)
    refine ⟨p j, fun i => ?_, fun i a => ?_⟩
    · rw [l]
      exact ⟨fun e => lt_of_not_ge fun b => e.not_ge
        (jm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩)), fun e => e.trans_le js⟩
    · have d : p i < p j := (l i).mpr (by omega)
      have : (p i - p j = -1) = (q i - q j = -1) := congr(($h).2.2 i j)
      have : p i - p j ≠ -1 := by rw [Ne, this]; omega
      omega
  · have hq (i) : q i < s :=
      lt_of_not_ge fun e => w ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    obtain ⟨u,b⟩ := (Set.finite_range p).bddAbove
    have b' (i) : p i < u+2-1 := by have : p i ≤ u := b (Set.mem_range_self i); omega
    exact ⟨u+2, fun i => iff_of_true (by have := b' i; omega) (hq i), fun i _ => b' i⟩

open OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing

private theorem compress (d : Disk B F) (hg : Ortho B F p g 0)
    {q : n → ℤ} (h : shape p = shape q) :
    ∃ B' F', Disk B' F' ∧ Ortho B' F' q g 0 := by
  choose t step next using knots h
  let B' := {B with L := (IteratedPeriods.standardPairing q).L}
  let F' (w : ℂ) : Filtration n := fun s => F w (t s)
  have std (s) : IteratedPeriods.standardFiltration p (t s) = IteratedPeriods.standardFiltration q s := by
    ext v
    simp_rw [OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.mem_standardFiltration, step]
  have frame {w S} (a : IteratedPeriods.PolarizedFlagFrame B (F w) p S) : IteratedPeriods.PolarizedFlagFrame B' (F' w) q S := by
    -- Route through interval to avoid costly conversion in the kernel.
    have interp (C : Pairing n) :
        C.steps = Finset.Icc (-(C.L : ℤ)) (C.L : ℤ) := rfl
    have steps : B'.steps = (IteratedPeriods.standardPairing q).steps :=
      (interp B').trans (interp (IteratedPeriods.standardPairing q)).symm
    refine ⟨a.isUnit, steps.symm ▸ (OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.standardPairing_frame q).step, ?_, a.diag.trans ?_⟩
    · funext s
      change _ = F w (t s)
      rw [← a.push]
      simp [push, std]
    · refine congrArg diagonal (funext fun i => ?_)
      have v : Even (p i) = Even (q i) := congr(($h).1 i)
      by_cases e : Even (p i)
      · rw [e.neg_one_zpow, (v.mp e).neg_one_zpow]
      · rw [(Int.not_even_iff_odd.mp e).neg_one_zpow,
          (Int.not_even_iff_odd.mp (fun f => e (v.mpr f))).neg_one_zpow]
  refine ⟨B',F',?_, hg.frames.mono (fun _ => frame), hg.smooth⟩
  intro w hw
  have across : ∃ S, IteratedPeriods.PolarizedFlagFrame B (F w) p S := by
    obtain ⟨u,hu,e⟩ := Pairing.isom_period
      (s := Metric.ball (0:ℂ) 1) Metric.isOpen_ball (convex_ball ..).isPreconnected
      (fun _ h => (d _ (by simpa using h)).1)
      (fun _ h => (d _ (by simpa using h)).2)
      (Metric.mem_ball_self one_pos) (y := w) (by simpa using hw)
    rw [← e]
    exact ⟨_,hg.frames.self_of_nhds.move hu⟩
  obtain ⟨S,a⟩ := across
  refine ⟨(frame a).positive, fun s => (d w hw).2.rank (t s), ?_⟩
  intro s v m
  obtain ⟨f,hf,e,df⟩ := (d w hw).2.lift (t s) v m
  refine ⟨f, ⟨hf.hol,hf.mem⟩, e, fun b => ?_⟩
  obtain ⟨x,eq⟩ := mat_surj a.isUnit (fderiv ℂ f w b)
  have hx := df b
  rw [← eq,a.mem] at hx
  rw [← eq,(frame a).mem]
  exact fun i hi => hx i (next s i hi)

private theorem any [DiskFrameJetBounds] (n : Type) [DecidableEq n] [Fintype n] :
    ∃ C > 0, Bound n C := by
  let f := shape (n := n)
  choose q hq using fun i : Set.range f => i.property
  choose c pos good using fun i => coarse (q i)
  obtain ⟨u,hu⟩ := (Set.finite_range c).bddAbove
  refine ⟨max u 1, by positivity, ?_⟩
  intro B F p g d hg v
  let i : Set.range f := ⟨f p,p,rfl⟩
  have e : shape p = shape (q i) := (hq i).symm
  obtain ⟨_,_,d',hg'⟩ := compress d hg e
  have a : theta p g 0 v = theta (q i) g 0 v := by
    ext j k
    have s : (p j - p k = -1) = (q i j - q i k = -1) := congr(($e).2.2 j k)
    simp [theta,shiftPart_apply,s]
  rw [psi,a]
  exact (good i d' hg' v).trans <| mul_le_mul_of_nonneg_right
    ((hu (Set.mem_range_self i)).trans (le_max_left ..)) (by positivity)

theorem Schwarz.of_prerequisites : Schwarz := by
  let : DiskFrameJetBounds := DiskFrameJetBounds.holds
  refine ⟨?_, ?_, fun r hg => r.harmonic hg, fun d h => d.pull h, ?_, any⟩
  · intro n _ _ B F z p S r a
    obtain ⟨_,_,e,q⟩ := r.normal a
    exact ⟨_,q.toOrtho,e,q.head⟩
  · intro n _ _ B F z r
    obtain ⟨p,S,f⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive r.self_of_nhds.1
    obtain ⟨g,_, -, q⟩ := r.normal (S := f.isUnit.unit) f
    exact ⟨p,g,q.toOrtho⟩
  · intro d
    choose c pos good using fun i : Fin (d+1) => any (Fin i.val)
    obtain ⟨u,hu⟩ := (Set.finite_range c).bddAbove
    refine ⟨max u 1, by positivity, ?_⟩
    intro m hm B F p g disk ortho v
    exact (good ⟨m,by omega⟩ disk ortho v).trans <| mul_le_mul_of_nonneg_right
      ((hu (Set.mem_range_self _)).trans (le_max_left ..)) (by positivity)

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
