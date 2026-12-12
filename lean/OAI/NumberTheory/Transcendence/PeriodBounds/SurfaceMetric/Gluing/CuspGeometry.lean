module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Gluing.SlopeBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurve
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspParameter
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes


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

/-! Parametrizations of the compactified cover. -/

def base (r : Roof R.p) (τ : ℍ) := r.cap.ι (r.q τ)

def wind (r : Roof R.p) (z : ℂ) := base r (ofComplex z)

def vane (i : s.I) (z : ℂ) := base r (s.β i • ofComplex z)

def high : Set ℂ := {z | 0 < z.im}

lemma high_open : IsOpen high := isOpen_lt continuous_const Complex.continuous_im

lemma high_coe (τ : ℍ) : (τ : ℂ) ∈ high := τ.im_pos

lemma wind_coe (τ : ℍ) : wind r τ = base r τ := by rw [wind, ofComplex_apply]

lemma high_of {z : ℂ} (hz : z ∈ high) : (ofComplex z : ℂ) = z := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private lemma wind_tile_aux (r : Roof R.p) {z : ℂ} (hz : z ∈ high)
    {g : ℍ → ℍ} (hg : Hol g) (hj : Function.Injective g) :
    LocalTile (base r ∘ g ∘ ofComplex) z := by
  let p := g ∘ ofComplex
  have hp (w) (hw : w ∈ high) : HolAt p w :=
    (hg _).comp _ (UpperHalfPlane.contMDiffAt_ofComplex hw)
  obtain ⟨U, hU, hm, hi⟩ := r.q_reg.cover.isLocalHomeomorph.isLocallyInjective (p z)
  obtain ⟨V, sub, hV, hzV⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (high_open.mem_nhds hz) ((hp z hz).continuousAt (hU.mem_nhds hm)))
  have iv : InjOn (base r ∘ p) V := by
    intro x hx y hy e
    have hp' := hi (sub hx).2 (sub hy).2 (r.cap.embed.injective e)
    rw [← high_of (sub hx).1, ← high_of (sub hy).1, hj hp']
  exact ⟨Tile.ofInjOn _ _ hV iv (fun w hw ↦
    (r.cap.hol.comp r.q_hol _).comp _ (hp w (sub hw).1)), hzV, fun _ _ ↦ rfl⟩

lemma wind_tile (r : Roof R.p) {z : ℂ} (hz : z ∈ high) :
    LocalTile (wind r) z :=
  wind_tile_aux r hz (g := id) contMDiff_id Function.injective_id

lemma vane_tile (i : s.I) {z : ℂ} (hz : z ∈ high) :
    LocalTile (vane s i) z := by
  refine wind_tile_aux r hz ?_ (MulAction.injective (s.β i))
  exact Axis.smul_hol (s.β i)

lemma vane_coe (i : s.I) (τ : ℍ) :
    vane s i τ = base r (s.β i • τ) := by rw [vane, ofComplex_apply]

/-! Regions. -/

def ridge (r : Roof R.p) (H : ℝ) : Set r.cap.X :=
  base r '' {τ | inCore H τ}

def disc (i : s.I) (H : ℝ) : Set ℂ :=
  ball 0 (cuspRadius (s.w i) H)

def hood (i : s.I) (H : ℝ) : Set r.cap.X :=
  (s.c i) '' disc s i H

lemma disc_mono (i : s.I) (le : H ≤ M) : disc s i M ⊆ disc s i H :=
  ball_subset_ball ((cuspRadius_strictAnti (s.pos i)).antitone le)

lemma disc_source (hh : 1 ≤ H) (i : s.I) :
    disc s i H ⊆ (s.c i).source := by
  rw [s.source]
  exact disc_mono s i hh

lemma hood_open (hh : 1 ≤ H) (i : s.I) : IsOpen (hood s i H) :=
  (s.c i).isOpen_image_of_subset_source isOpen_ball (disc_source s hh i)

lemma hood_target (hh : 1 ≤ H) (i : s.I) :
    hood s i H ⊆ (s.c i).target := by
  rintro _ ⟨z, hz, rfl⟩
  exact (s.c i).map_source (disc_source s hh i hz)

lemma hood_unique (hh : 1 ≤ H) {i j : s.I} {x : r.cap.X}
    (hi : x ∈ hood s i H) (hj : x ∈ hood s j H) : i = j := by
  by_contra h
  exact disjoint_left.mp (s.disjoint h) (hood_target s hh i hi) (hood_target s hh j hj)

lemma disc_zero (i : s.I) (H : ℝ) : 0 ∈ disc s i H :=
  mem_ball_self (cuspRadius_pos ..)

lemma q_disc (i : s.I) {τ : ℍ} (ht : H < τ.im) :
    qParam (s.w i) τ ∈ disc s i H := (q_ball_iff (s.pos i) τ H).mpr ht

lemma param (i : s.I) {τ : ℍ} (ht : 1 < τ.im) :
    s.c i (qParam (s.w i) τ) = vane s i τ :=
  (s.param i τ ht).trans (vane_coe ..).symm

variable [Triad]

lemma ridge_mono (r : Roof R.p) (le : H ≤ M) : ridge r H ⊆ ridge r M :=
  image_mono (fun _ ht ↦ Triad.core_mono le ht)

lemma ridge_base (r : Roof R.p) (τ : ℍ) :
    base r τ ∈ ridge r H ↔ inCore H τ := by
  refine ⟨?_, fun h ↦ ⟨τ,h,rfl⟩⟩
  rintro ⟨v,hv,e⟩
  exact (Triad.core_q R r (r.cap.embed.injective e) _).mp hv

lemma ridge_vane (i : s.I) {τ : ℍ} (ht : 1 ≤ τ.im) :
    vane s i τ ∈ ridge r H ↔ τ.im ≤ H := by
  rw [vane_coe, ridge_base, Triad.core_smul, Triad.core_high ht]

lemma hood_off (hh : 1 ≤ H) (i : s.I) :
    hood s i H ⊆ (ridge r H)ᶜ := by
  rintro _ ⟨z, hz, rfl⟩
  by_cases he : z = 0
  · subst z
    rintro ⟨τ, -, e⟩
    exact s.tip_out i ⟨_, e⟩
  obtain ⟨τ, ht, rfl⟩ := q_surj_ball (s.pos i) (zero_le_one.trans hh) hz he
  have h1 := hh.trans_lt ht
  rw [param s i h1, mem_compl_iff, ridge_vane s i h1.le]
  exact ht.not_ge

omit [Triad] in
lemma on_hood (hh : 1 ≤ H) {x : r.cap.X} (hx : x ∉ ridge r H) :
    ∃ i, x ∈ hood s i H := by
  by_cases h : x ∈ range r.cap.ι
  · obtain ⟨y, rfl⟩ := h
    obtain ⟨τ, rfl⟩ := r.q_reg.surj y
    obtain ⟨i, v, hv, e⟩ := (s.tails H τ).mp (fun hc ↦ hx ⟨τ, hc, rfl⟩)
    rw [e]
    exact ⟨i, _, q_disc s i hv, s.param i v (hh.trans_lt hv)⟩
  · obtain ⟨i, rfl⟩ := s.centers.ge h
    exact ⟨i, _, disc_zero s i H, rfl⟩

include s in
lemma ridge_closed (hh : 1 ≤ H) : IsClosed (ridge r H) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨i, hi⟩ := on_hood s hh hx
  exact mem_of_superset ((hood_open s hh i).mem_nhds hi) (hood_off s hh i)

include s in
lemma ridge_nhds (hh : 1 ≤ H) (lt : H < M) {x : r.cap.X} (hx : x ∈ ridge r H) :
    ridge r M ∈ 𝓝 x := by
  have hi (i : s.I) : ∀ᶠ y in 𝓝 x, y ∉ hood s i M := by
    have h : closedBall 0 (cuspRadius (s.w i) M) ⊆ disc s i H :=
      closedBall_subset_ball ((cuspRadius_strictAnti (s.pos i)) lt)
    have c := (isCompact_closedBall ..).image_of_continuousOn
      ((s.c i).continuousOn.mono (h.trans (disc_source s hh i)))
    filter_upwards [c.isClosed.isOpen_compl.mem_nhds
      (show x ∈ _ from fun hm ↦ hood_off s hh i (image_mono h hm) hx)]
      with y hy
    exact fun hm ↦ hy (image_mono ball_subset_closedBall hm)
  filter_upwards [eventually_all.mpr hi] with y hy
  by_contra hm
  obtain ⟨i, hi'⟩ := on_hood s (hh.trans lt.le) hm
  exact hy i hi'

section
omit [Triad]

def altitude (i : s.I) (z : ℂ) := (invQParam (s.w i) z).im

lemma altitude_log (i : s.I) (z : ℂ) :
    altitude s i z = -(s.w i : ℝ) / (2 * π) * Real.log ‖z‖ := im_invQParam ..

lemma altitude_radius (i : s.I) {z : ℂ} (hz : z ≠ 0) :
    cuspRadius (s.w i) (altitude s i z) = ‖z‖ := by
  have hw := s.pos i
  rw [cuspRadius, altitude_log, show
      -2 * π * (-(s.w i : ℝ) / (2 * π) * Real.log ‖z‖) / s.w i =
      Real.log ‖z‖ by field_simp, Real.exp_log (by positivity)]

lemma altitude_iff (i : s.I) {z : ℂ} (hz : z ≠ 0) :
    z ∈ disc s i H ↔ H < altitude s i z := by
  rw [disc, mem_ball_zero_iff, ← altitude_radius s i hz]
  exact (cuspRadius_strictAnti (s.pos i)).lt_iff_gt

lemma altitude_q (i : s.I) (τ : ℍ) :
    altitude s i (qParam (s.w i) τ) = τ.im := by
  apply (cuspRadius_strictAnti (s.pos i)).injective
  rw [altitude_radius s i (qParam_ne_zero _), norm_qParam]
  rfl

private lemma real_bound {w : ℝ} (h : 0 ≤ w) (z : ℂ) :
    (invQParam w z).re ∈ Icc (-w) w := by
  have eq : (invQParam w z).re = w * z.arg / (2 * π) := by
    rw [invQParam, ← div_div, Complex.div_I]
    rw [show (w : ℂ) / (2 * π) = ((w / (2 * π) : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.mul_re]
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
    ring
  rw [eq, mem_Icc, ← abs_le, abs_div, abs_of_pos Real.two_pi_pos,
    div_le_iff₀ Real.two_pi_pos, abs_mul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_arg_le_pi z).trans (by linarith [Real.pi_pos])) h

end

/-! Lipschitz criterion on three pieces. -/

variable {X : Type u} [MetricSpace X] {D : Type}

structure Span (H : ℝ) (f : D → r.cap.X → X) : Prop where
  core : ∀ z ∈ high, ∃ U ∈ 𝓝 z, ∃ K, ∀ d, LipschitzOnWith K (f d ∘ wind r)
    (U ∩ high ∩ wind r ⁻¹' ridge r H)
  side : ∀ i z, H ≤ (z : ℂ).im → ∃ U ∈ 𝓝 z, ∃ K, ∀ d,
    LipschitzOnWith K (f d ∘ vane s i) (U ∩ {w | H ≤ w.im})
  tip : ∀ i, ∃ U ∈ 𝓝 (0 : ℂ), ∃ K, ∀ d, LipschitzOnWith K (f d ∘ s.c i) U

variable {s} {f : D → r.cap.X → X}

private lemma Span.core_seam (h : Span s H f) (hh : 1 ≤ H) :
    Seam f (ridge r H) := by
  obtain ⟨K, hK, lift⟩ := Triad.core_lift R r H
  let W := (fun τ : ℍ ↦ (τ : ℂ)) '' (K ∩ base r ⁻¹' ridge r H)
  have hc : Continuous (base r) := r.cap.embed.continuous.comp r.q_hol.continuous
  have hW : IsCompact W := (hK.inter_right ((ridge_closed s hh).preimage hc)).image
    UpperHalfPlane.continuous_coe
  have hwh : W ⊆ high := by rintro _ ⟨τ,-,rfl⟩; exact high_coe τ
  have hwr : W ⊆ wind r ⁻¹' ridge r H := by
    rintro _ ⟨τ, ⟨-, ht⟩,rfl⟩
    rw [mem_preimage, wind_coe]
    exact ht
  refine (Seam.compact hW (fun _ hz ↦ wind_tile r (hwh hz)) ?_).mono ?_
  · intro z hz
    obtain ⟨U, hU, L, hl⟩ := h.core z (hwh hz)
    exact ⟨_, inter_mem_nhdsWithin W hU, L,
      fun d ↦ (hl d).mono (fun _ hx ↦ ⟨⟨hx.2, hwh hx.1⟩, hwr hx.1⟩)⟩
  · rintro _ ⟨τ, ht, rfl⟩
    obtain ⟨v, hv, e⟩ := lift _ ht
    have g : base r v = base r τ := congrArg r.cap.ι e
    exact ⟨v, ⟨v, ⟨hv, ⟨τ, ht, g.symm⟩⟩, rfl⟩, (wind_coe _).trans g⟩

omit [Triad] in
private lemma Span.hood_seam (h : Span s H f) (hh : 1 ≤ H) (i : s.I) :
    Seam f (hood s i H) := by
  obtain ⟨U, hU, K, hk⟩ := h.tip i
  obtain ⟨ε, he, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hU ((s.c i).open_source.mem_nhds (s.zero_source i)))
  have tip : Seam f ((s.c i) '' closedBall 0 ε) :=
    Seam.piece (isCompact_closedBall ..) (sub.trans inter_subset_right)
      (fun d ↦ (hk d).mono (sub.trans inter_subset_left))
  let w : ℝ := s.w i
  have hw : 0 < w := Nat.cast_pos.mpr (s.pos i)
  let M := -w / (2 * π) * Real.log ε
  let P := Complex.reProdIm (Icc (-w) w) (Icc H M)
  have tall : P ⊆ high := fun _ hz ↦ lt_of_lt_of_le (by norm_num) (hh.trans hz.2.1)
  have strip : Seam f (vane s i '' P) := by
    refine Seam.compact (isCompact_Icc.reProdIm isCompact_Icc)
      (fun _ hz ↦ vane_tile s i (tall hz)) ?_
    intro z hz
    obtain ⟨V, hV, L, hl⟩ := h.side i z hz.2.1
    exact ⟨_, inter_mem_nhdsWithin P hV, L,
      fun d ↦ (hl d).mono (fun _ hx ↦ ⟨hx.2, hx.1.2.1⟩)⟩
  refine (tip.union strip).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  rcases le_or_gt ‖z‖ ε with le|gt
  · exact Or.inl ⟨z, mem_closedBall_zero_iff.mpr le, rfl⟩
  right
  have nz := norm_pos_iff.mp (he.trans gt)
  have lo := (altitude_iff s i nz).mp hz
  have up : altitude s i z ≤ M := by
    rw [altitude_log]
    exact mul_le_mul_of_nonpos_left (Real.log_le_log he gt.le)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le) (by positivity))
  have hP : invQParam w z ∈ P := ⟨real_bound hw.le z, lo.le, up⟩
  let τ : ℍ := ⟨_, tall hP⟩
  refine ⟨τ, hP, (param s i (τ := τ) (hh.trans_lt lo)).symm.trans ?_⟩
  exact congrArg _ (qParam_right_inv hw.ne' nz)

lemma Span.even (h : Span s H f) (hh : 1 ≤ H) : EvenLip f := by
  refine Seam.even (((h.core_seam hh).union (Seam.iUnion (h.hood_seam hh))).mono ?_)
  intro x _
  by_cases hx : x ∈ ridge r H
  · exact Or.inl hx
  exact Or.inr (mem_iUnion.mpr (on_hood s hh hx))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing
