module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.MatSeries
public import OAI.NumberTheory.Transcendence.Curves.Localization.Geometry

/-!
# Improving the cusp disk

Agreement very near the cusp (*all* cusp paths) forces the whole
cusp disk as convergence disk and agreement there.

We also give explicit short access paths to the outer portion of this disk.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Curves Curves.Kernel Path.Homotopic.Quotient
open Filter Metric
open scoped Topology

local notation "cl" => Path.Homotopic.Quotient.mk

variable {B : Base}

namespace Base

variable (B)

/-- Radius used in `Base.InCusp`. -/
def cuspR : ℝ := 2 * (B.a:ℝ)

lemma anchor_lt : (B.a:ℝ) < B.cuspR := by unfold cuspR; linarith [B.pos_real]

lemma cuspR_pos : 0 < B.cuspR := B.pos_real.trans B.anchor_lt

lemma cuspR_le : B.cuspR ≤ 1 := by
  have h : 10 * (B.a:ℝ) ≤ 1 := by exact_mod_cast B.small
  unfold cuspR; linarith

lemma anchor_norm_lt : ‖(B.anchor:ℂ)‖ < B.cuspR :=
  lt_of_eq_of_lt B.norm_a B.anchor_lt

lemma plane_of_cusp {z : ℂ} (hz : 0 < ‖z‖) (hz' : ‖z‖ ≤ B.cuspR) :
    z ∈ B.plane := B.mem_plane (norm_pos_iff.mp hz)
      (hz'.trans (by unfold cuspR; linarith [B.pos_real]))

lemma norm_le_puncture_dist {z a : ℂ} (hz : ‖z‖ ≤ B.cuspR) (ha : a ∈ B.poles) :
    ‖z‖ ≤ dist z a := by
  by_cases h : a = 0
  · simp [h]
  unfold cuspR at hz
  linarith [B.pos_real, B.clear a ha h, norm_sub_norm_le a z, dist_eq_norm a z, dist_comm z a]

variable {B} {x y z : B.plane}

lemma InCusp.target {p : Path x y} (hp : B.InCusp p) : ‖(y:ℂ)‖ < B.cuspR := by
  simpa [cuspR] using hp 1

lemma InCusp.trans {p : Path x y} {q : Path y z} (hp : B.InCusp p) (hq : B.InCusp q) :
    B.InCusp (p.trans q) := by
  intro t; rw [Path.trans_apply]
  split
  · exact hp _
  · exact hq _

open Complex in
private theorem spiral (hx : ‖(x:ℂ)‖ < B.cuspR) :
    ∃ p : Path B.anchor x, B.InCusp p ∧
      (∀ t, min (B.a:ℝ) ‖(x:ℂ)‖ ≤ ‖(p t : ℂ)‖) ∧
      (∀ s t, dist (p s) (p t) ≤ (9 * (B.a:ℝ)) * dist s t) := by
  let r : ℝ → ℝ := AffineMap.lineMap (B.a:ℝ) ‖(x:ℂ)‖
  let e := fun t : ℝ => exp (((t * arg x : ℝ):ℂ) * I)
  let f := fun t => (r t : ℂ) * e t

  have hr : Set.MapsTo r (Set.Icc 0 1) (Set.Ioo 0 B.cuspR) :=
    (convex_Ioo _ _).mapsTo_lineMap ⟨B.pos_real, B.anchor_lt⟩
      ⟨norm_pos_iff.mpr (B.ne_zero x), hx⟩
  have he (t : ℝ) : ‖e t‖ = 1 := norm_exp_ofReal_mul_I _
  let g := fun t => ((‖(x:ℂ)‖ - B.a : ℝ) : ℂ) * e t +
    (r t : ℂ) * (e t * ((arg x : ℂ) * I))
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    apply HasDerivAt.mul AffineMap.hasDerivAt_lineMap.ofReal_comp
    have ht : HasDerivAt (fun t : ℝ => t * arg x) (arg x) t := by
      simpa using (hasDerivAt_id' t).mul_const (arg x)
    exact (ht.ofReal_comp.mul_const I).cexp
  have hb (t : ℝ) (ht : t ∈ Set.Icc 0 1) : ‖g t‖ ≤ 9 * (B.a:ℝ) := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul, he, norm_real, Real.norm_eq_abs, norm_I, mul_one, one_mul,
      abs_of_pos (hr ht).1]
    have hm := mul_le_mul (hr ht).2.le ((abs_arg_le_pi x).trans Real.pi_le_four)
      (abs_nonneg _) B.cuspR_pos.le
    unfold cuspR at hm hx
    rw [abs_eq_max_neg, ← max_add_add_right, max_le_iff]
    constructor <;> linarith only [hm, hx, norm_nonneg (x:ℂ)]

  have hn (t : unitInterval) : ‖f t‖ = r t := by
    simp only [f, norm_mul, he, norm_real, Real.norm_eq_abs, mul_one,
      abs_of_pos (hr t.prop).1]
  have hc (t : unitInterval) : ‖f t‖ < B.cuspR := (hn t).trans_lt (hr t.prop).2
  let p : Path B.anchor x :=
    { toFun := fun t => ⟨f t, B.plane_of_cusp
        ((hr t.prop).1.trans_eq (hn t).symm) (hc t).le⟩
      continuous_toFun :=
        ((continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt).comp
          continuous_subtype_val).subtype_mk _
      source' := by apply Subtype.ext; simp [f, r, e]
      target' := by apply Subtype.ext; simp [f, r, e] }
  refine ⟨p, hc, fun t => ?_, fun s t => ?_⟩
  · apply le_trans _ (hn t).ge
    change r t ∈ Set.Ici _
    exact (convex_Ici _).mapsTo_lineMap (min_le_left _ _) (min_le_right _ _) t.prop
  · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hd z).hasDerivWithinAt) hb t.prop s.prop

theorem exists_inCusp (hx : ‖(x:ℂ)‖ < B.cuspR) :
    ∃ p : Path B.anchor x, B.InCusp p :=
  (spiral hx).imp fun _ => And.left

theorem exists_short_inCusp {R : ℝ} (hg : JetGeometry B R)
    (hx : ‖(x:ℂ)‖ < B.cuspR) (hl : (B.a:ℝ)/4 ≤ ‖(x:ℂ)‖) :
    ∃ p : Path B.anchor x, B.InCusp p ∧ Short R 100 (cl p) := by
  obtain ⟨p, hc, hlow, hd⟩ := spiral hx
  have high (t) : ‖(p t:ℂ)‖ ≤ B.cuspR := (hc t).le
  have far (t) {a} (ha : a ∈ B.poles) : (B.a:ℝ)/4 ≤ dist (p t:ℂ) a :=
    (le_min (by linarith [B.pos_real]) hl).trans
      ((hlow t).trans (B.norm_le_puncture_dist (high t) ha))
  have hr : 1/R ≤ (B.a:ℝ)/4 := (div_le_iff₀ hg.pos).mpr (by linarith [hg.clear])
  have core (t) : InCore R (p t) :=
    ⟨(high t).trans (B.cuspR_le.trans hg.one_le), fun ha => hr.trans (far t ha)⟩
  refine ⟨p, hc, short_of_motion (by decide) fun s t h => ?_⟩
  have := (hd s t).trans (mul_le_mul_of_nonneg_left h (by linarith [B.pos_real]))
  exact ⟨core s, core t, fun ha => by linarith [far s ha, B.pos_real],
    fun ha => by linarith [far t ha, B.pos_real]⟩

/-- Path classes inside the cusp disk. -/
def LocalPath (p : πpath x y) : Prop := ∃ q : Path x y, cl q = p ∧ B.InCusp q

theorem InCusp.localPath {p : Path x y} (hp : B.InCusp p) : LocalPath (cl p) :=
  ⟨p, rfl, hp⟩

theorem LocalPath.target {p : πpath x y} (hp : LocalPath p) : ‖(y:ℂ)‖ < B.cuspR :=
  hp.choose_spec.2.target

theorem LocalPath.trans {p : πpath x y} {q : πpath y z} (hp : LocalPath p)
    (hq : LocalPath q) : LocalPath (p.trans q) := by
  obtain ⟨p,rfl,hp⟩ := hp
  obtain ⟨q,rfl,hq⟩ := hq
  rw [← mk_trans]
  exact (hp.trans hq).localPath

theorem LocalPath.direct (hx : ‖(x:ℂ)‖ < B.cuspR) (hy : ‖(y:ℂ)‖ < B.cuspR)
    (hs : segment ℝ (x:ℂ) y ⊆ B.plane) : LocalPath (direct x y) := by
  rw [direct_eq hs]
  refine ⟨_, rfl, fun t => ?_⟩
  rw [← mem_ball_zero_iff] at hx hy
  exact mem_ball_zero_iff.mp ((convex_ball _ _).segment_subset hx hy (segPathRep_mem hs t))

theorem eventually_localPath_direct (hx : ‖(x:ℂ)‖ < B.cuspR) :
    ∀ᶠ z in 𝓝 (x:ℂ), LocalPath (direct x (toU _ z)) := by
  have hs : ∀ᶠ z in 𝓝 (x:ℂ), segment ℝ (x:ℂ) z ⊆ B.plane :=
    eventually_segment_subset (isOpen_U _) (by simp)
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx),
    eventually_coe_toU x, hs] with z hz he hs
  exact .direct hx (by rwa [he]) (by rwa [he])

/-! ## Disk extension -/

section
variable (f : {x : B.plane} → πpath B.anchor x → ℂ)
  (hf : ∀ {x : B.plane} (p : πpath B.anchor x),
    AnalyticAt ℂ (fun z => f (p.trans (direct x (toU _ z)))) (x:ℂ))

include hf in
theorem analytic_branch (p : πpath B.anchor x) {z : ℂ}
    (hs : segment ℝ (x:ℂ) z ⊆ B.plane) :
    AnalyticAt ℂ (fun w => f (p.trans (direct x (toU _ w)))) z := by
  let y : B.plane := ⟨z, hs (right_mem_segment ..)⟩
  apply (hf (p.trans (direct x y))).congr
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans (y := y) hs)]
    with w hw
  rw [trans_assoc, hw]

include hf in
/-- Independence of path inside the disk propagates from any smaller disk. -/
theorem local_path_independence {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ {y : B.plane}, ‖(y:ℂ)‖ < δ → ∀ {p q : πpath B.anchor y},
      LocalPath p → LocalPath q → f p = f q)
    {p q : πpath B.anchor x} (hp : LocalPath p) (hq : LocalPath q) :
    f p = f q := by
  have hx := norm_pos_iff.mpr (B.ne_zero x)
  let U := ball (x:ℂ) ‖(x:ℂ)‖ ∩ ball 0 B.cuspR
  have ho : IsOpen U := isOpen_ball.inter isOpen_ball
  have hc : Convex ℝ U := (convex_ball ..).inter (convex_ball ..)
  have hxU : (x:ℂ) ∈ U := ⟨mem_ball_self hx, mem_ball_zero_iff.mpr hp.target⟩
  have hs : U ⊆ B.plane := by
    intro z hz
    apply B.plane_of_cusp _ (mem_ball_zero_iff.mp hz.2).le
    refine norm_pos_iff.mpr ?_
    rintro rfl
    simpa using hz.1
  have hseg {z} (hz : z ∈ U) : segment ℝ (x:ℂ) z ⊆ B.plane :=
    (hc.segment_subset hxU hz).trans hs
  have ha (w : πpath B.anchor x) :
      AnalyticOnNhd ℂ (fun z => f (w.trans (direct x (toU _ z)))) U :=
    fun _ hz => analytic_branch f hf w (hseg hz)

  have hz : (0:ℂ) ∈ closure (ball (x:ℂ) ‖(x:ℂ)‖) := by
    rw [closure_ball (x:ℂ) hx.ne']
    simp
  obtain ⟨z, ⟨hz₁,hz₂⟩, hz₃⟩ := mem_closure_iff.mp hz (ball 0 δ ∩ ball 0 B.cuspR)
    (isOpen_ball.inter isOpen_ball) ⟨mem_ball_self hδ, mem_ball_self B.cuspR_pos⟩
  have hzU : z ∈ U := ⟨hz₃,hz₂⟩
  suffices he : (fun z => f (p.trans (direct x (toU _ z)))) =ᶠ[𝓝 z]
      (fun z => f (q.trans (direct x (toU _ z)))) by
    have hfinish (y : B.plane) (hy : y = x)
        (h : f (p.trans (direct x y)) = f (q.trans (direct x y))) : f p = f q := by
      subst y; simpa using h
    apply hfinish _ (toU_coe x)
    exact (ha p).eqOn_of_preconnected_of_eventuallyEq (ha q) hc.isPreconnected
      hzU he hxU
  filter_upwards [isOpen_ball.mem_nhds hz₁, ho.mem_nhds hzU] with w hw hwU
  have hwu : (toU B.poles w : ℂ) ∈ U := by rwa [coe_toU (hs hwU)]
  have hl : LocalPath (direct x (toU _ w)) :=
    .direct hp.target (mem_ball_zero_iff.mp hwu.2) (hseg hwu)
  exact h (by rwa [coe_toU (hs hwU), ← mem_ball_zero_iff]) (hp.trans hl) (hq.trans hl)

theorem hasSum_at_zero (a : ℕ → ℂ) : HasSum (fun n => a n * (0:ℂ)^n) (a 0) := by
  simpa only [pow_zero, mul_one] using hasSum_single (f := fun n => a n * (0:ℂ)^n) 0
    (fun n hn => by rw [zero_pow hn, mul_zero])

include hf in
theorem cusp_hasSum (a : ℕ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ (y : B.plane), ‖(y:ℂ)‖ < δ → ∀ p : Path B.anchor y, B.InCusp p →
      HasSum (fun n => a n * (y:ℂ)^n) (f (cl p)))
    (p : Path B.anchor x) (hp : B.InCusp p) :
    HasSum (fun n => a n * (x:ℂ)^n) (f (cl p)) := by
  have hi {y : B.plane} {p q : πpath B.anchor y} (hp : LocalPath p) (hq : LocalPath q) :
      f p = f q := by
    refine local_path_independence f hf hδ ?_ hp hq
    rintro z hz p q ⟨p,rfl,hp⟩ ⟨q,rfl,hq⟩
    exact (h z hz p hp).unique (h z hz q hq)
  have hpt (z : ℂ) : ∃ c : ℂ, (z = 0 → c = a 0) ∧ ∀ {y : B.plane}, z = (y:ℂ) →
      ∀ q : πpath B.anchor y, LocalPath q → c = f q := by
    by_cases he : ∃ y : B.plane, z = (y:ℂ) ∧ ∃ q : πpath B.anchor y, LocalPath q

    · obtain ⟨y,rfl,q,hq⟩ := he
      refine ⟨f q, fun hz => (B.ne_zero y hz).elim, fun {w} e => ?_⟩
      obtain rfl : y = w := Subtype.ext e
      exact fun _ => hi hq
    · exact ⟨a 0, fun _ => rfl, fun {y} e q hq => (he ⟨y,e,q,hq⟩).elim⟩
  choose g h0 hg using hpt
  have hs : ∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun n => a n * (z - 0)^n) (g z) := by
    filter_upwards [ball_mem_nhds 0 hδ, ball_mem_nhds 0 B.cuspR_pos] with z hz hz'
    rw [mem_ball_zero_iff] at hz hz'
    simp only [sub_zero]
    by_cases he : z = 0
    · rw [he, h0 0 rfl]; exact hasSum_at_zero _
    let y : B.plane := ⟨z, B.plane_of_cusp (norm_pos_iff.mpr he) hz'.le⟩
    obtain ⟨q,hq⟩ := exists_inCusp (x := y) hz'
    rw [hg z (y := y) rfl _ hq.localPath]
    exact h y hz q hq
  have ha : AnalyticOnNhd ℂ g (ball 0 B.cuspR) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    by_cases he : z = 0
    · rw [he]; exact analyticAt_of_eventually_hasSum hs
    let y : B.plane := ⟨z, B.plane_of_cusp (norm_pos_iff.mpr he) hz.le⟩
    obtain ⟨q,hq⟩ := exists_inCusp (x := y) hz
    apply (hf (cl q)).congr
    filter_upwards [eventually_coe_toU y, eventually_localPath_direct hq.target]
      with w hw hd
    exact (hg w hw.symm _ (hq.localPath.trans hd)).symm
  rw [← hg (x:ℂ) rfl _ hp.localPath]
  simpa only [coeff_taylorSeries_of_eventually_hasSum hs, sub_zero] using
    hasSum_taylorSeries ha.differentiableOn (mem_ball_zero_iff.mpr hp.target)

end
end Base

/-! ## Application to core data -/

open Matrix
open scoped Matrix.Norms.Operator PowerSeries

theorem Core.matches_cusp_all {T F : Type}
    [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    (C : Core T F) {x : C.plane} (p : Path C.anchor x) (hp : C.InCusp p) :
    (∀ i, HasSum (fun j => ((PowerSeries.coeff j (C.rd i):ℚ) : ℂ) * (x:ℂ)^j)
      (((fun i => (C.R i : ℂ)) ᵥ* (C.A (cl p))⁻¹.val) i)) ∧
    (∀ i, HasSum (fun j => ((PowerSeries.coeff j (C.wd i):ℚ) : ℂ) * (x:ℂ)^j)
      (((C.A (cl p)).val.toBlocks₁₁ *ᵥ C.W) i)) := by
  obtain ⟨δ, hδ, h⟩ := C.matches_cusp
  constructor
  · intro i
    refine Base.cusp_hasSum
      (fun q => ((fun i => (C.R i : ℂ)) ᵥ* (C.A q)⁻¹.val) i) ?_ _
      hδ (fun _ hx _ hp => (h _ hx _ hp).1 i) p hp
    intro y q
    have ha := analyticAt_op_iff.mpr (C.A_analytic q)
    exact Finset.analyticAt_fun_sum _ fun j _ =>
      analyticAt_const.mul (ha.op_unit_inv.op_apply j i)
  · intro i
    refine Base.cusp_hasSum (fun q => ((C.A q).val.toBlocks₁₁ *ᵥ C.W) i)
      ?_ _ hδ (fun _ hx _ hp => (h _ hx _ hp).2 i) p hp
    intro y q
    exact Finset.analyticAt_fun_sum _ fun _ _ => (C.A_analytic q _ _).mul analyticAt_const

/-! ## Payload stations -/

variable {S M : ℕ → Type}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

namespace Payload

/-- A local branch, extended to the plane using `direct`. -/
abbrev branch (P : Payload B S M) (i : ℕ) {x : B.plane}
    (p : πpath B.anchor x) (z : ℂ) :=
  P.along i (p.trans (direct x (toU _ z)))

variable {P : Payload B S M} {q i : ℕ} {x y : B.plane}

theorem Valid.branch_self (hp : P.Valid q) (hi : i < q)
    (p : πpath B.anchor x) : AnalyticAt ℂ (P.branch i p) (x:ℂ) := by
  have h := analyticAt_op_iff.mpr ((hp.stage (i+1) hi).analytic p)
  have k := analyticAt_op_iff.mpr ((hp.stage i hi.le).analytic p)
  exact ((h.op_kron analyticAt_const).op_mul analyticAt_const).op_mul
    (k.op_unit_inv.op_kron analyticAt_const)

theorem Valid.analyticAt_branch (hp : P.Valid q) (hi : i < q)
    (p : πpath B.anchor x) {z : ℂ} (hs : segment ℝ (x:ℂ) z ⊆ B.plane) :
    AnalyticAt ℂ (P.branch i p) z :=
  analyticAt_op_iff.mpr fun j k => Base.analytic_branch
    (fun w => P.along i w j k) (fun w => (hp.branch_self hi w).op_apply j k) p hs

theorem branch_next (P : Payload B S M) (i : ℕ) (p : πpath B.anchor x)
    (hs : segment ℝ (x:ℂ) y ⊆ B.plane) :
    P.branch i p =ᶠ[𝓝 (y:ℂ)] P.branch i (p.trans (direct x y)) := by
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans hs)]
    with z hz
  rw [branch, branch, trans_assoc, hz]

theorem Valid.cusp_all (hp : P.Valid q) (hi : i < q) (p : Path B.anchor x)
    (hc : B.InCusp p) (j k) :
    HasSum (fun n => PowerSeries.coeff n (P.station i j k) * (x:ℂ)^n)
      (P.along i (cl p) j k) := by
  obtain ⟨δ,hδ,h⟩ := hp.cusp i hi
  exact Base.cusp_hasSum (fun w => P.along i w j k)
    (fun w => (hp.branch_self hi w).op_apply j k) _ hδ
    (fun _ hx _ hp => h _ hx _ hp j k) p hc

end Payload

theorem Base.cusp_expands (A : PowerSeries ℂ)
    (hs : ∀ {x : B.plane} (p : Path B.anchor x), B.InCusp p →
      Summable (fun n => PowerSeries.coeff n A * (x:ℂ)^n)) :
    let f := fun z => ∑' n, PowerSeries.coeff n A * z^n
    AnalyticOnNhd ℂ f (ball 0 B.cuspR) ∧ taylorSeries 0 f = A := by
  intro f
  have h (z : ℂ) (hz : z ∈ ball 0 B.cuspR) :
      HasSum (fun n => PowerSeries.coeff n A * (z - 0)^n) (f z) := by
    suffices Summable (fun n => PowerSeries.coeff n A * z^n) by
      simpa only [sub_zero] using this.hasSum
    by_cases he : z = 0
    · subst z
      exact (Base.hasSum_at_zero (fun n => PowerSeries.coeff n A)).summable
    rw [mem_ball_zero_iff] at hz
    let x : B.plane := ⟨z, B.plane_of_cusp (norm_pos_iff.mpr he) hz.le⟩
    obtain ⟨p,hp⟩ := Base.exists_inCusp (x := x) hz
    exact hs (x := x) p hp
  refine ⟨analyticOnNhd_ball_of_hasSum h, (eventually_hasSum_iff.mp ?_).2⟩
  filter_upwards [ball_mem_nhds 0 B.cuspR_pos] using h

namespace Payload

/-- Evaluate station on the cusp disk. -/
def stationFn (P : Payload B S M) (i : ℕ) (z : ℂ) :
    Matrix (S (i+1) × M (i+1)) (S i × M i) ℂ :=
  of fun j k => ∑' n, PowerSeries.coeff n (P.station i j k) * z^n

namespace Valid

variable {P : Payload B S M} {q i : ℕ} {x : B.plane}

theorem analytic_stationFn (hp : P.Valid q) (hi : i < q) :
    AnalyticOnNhd ℂ (P.stationFn i) (ball 0 B.cuspR) :=
  fun z hz => analyticAt_op_iff.mpr fun j k =>
    (Base.cusp_expands (B := B) (P.station i j k)
      (fun p h => (hp.cusp_all hi p h j k).summable)).1 z hz

theorem stationFn_series (hp : P.Valid q) (hi : i < q) :
    matSeries 0 (P.stationFn i) = P.station i :=
  Matrix.ext fun j k => (Base.cusp_expands (B := B) (P.station i j k)
    (fun p h => (hp.cusp_all hi p h j k).summable)).2

theorem stationFn_eq (hp : P.Valid q) (hi : i < q) {p : πpath B.anchor x}
    (hc : Base.LocalPath p) :
    P.stationFn i x = P.along i p := by
  obtain ⟨p,rfl,hc⟩ := hc
  exact Matrix.ext fun j k => (hp.cusp_all hi p hc j k).tsum_eq

theorem stationFn_germ (hp : P.Valid q) (hi : i < q) {p : πpath B.anchor x}
    (hc : Base.LocalPath p) :
    P.stationFn i =ᶠ[𝓝 (x:ℂ)] P.branch i p := by
  filter_upwards [eventually_coe_toU x, Base.eventually_localPath_direct hc.target]
    with z hz hd
  exact (congrArg _ hz.symm).trans (hp.stationFn_eq hi (hc.trans hd))

end Valid
end Payload
end OAI.NumberTheory.Transcendence.MumfordTate.L
