module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.SurfaceFilling
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskInsertion
public import OAI.NumberTheory.Transcendence.Schanuel.Subharmonic.Strip

/-!
# Comparing on the collar

*Arithmetic estimates* C.8. Use `Tester`s for a two-boundary comparison on
a finite-width collar. Also the sharper comparison with a chord
given angular estimates, as in the manuscript.

The testing subharmonic principle ports `WHolo.psh₂` to
three arguments. For the strip maximum principle itself we use
the strip lemma `exists_strip`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

variable {X : Type*} [MetricSpace X] [WSpace X]
  {c : X → X → ℝ → ℝ}

namespace Tester

theorem relax (hc : Tester c) {x y : X} {a b : ℝ}
    (h : c x y a ≤ 0) (hle : a ≤ b) : c x y b ≤ 0 :=
  (hc.anti x y hle).trans h

theorem swap (hc : Tester c) : Tester (fun x y => c y x) where
  continuous := hc.continuous.comp (f := fun p : X × X × ℝ => (p.2.1, p.1, p.2.2)) (by fun_prop)
  average u v := hc.average v u
  anti x y := hc.anti y x
  self := hc.self

theorem distance : Tester (fun (x y : X) t => dist x y - t) where
  continuous := by fun_prop
  average u v r := by
    rw [integral_sub (loop_integrable (u.continuous.dist v.continuous))
      (loop_integrable r.continuous)]
    exact sub_le_sub (dist_wCenter_le ..) le_rfl
  anti _ _ _ _ h := sub_le_sub le_rfl h
  self x := by simp

local notation "D" => closedBall (0 : ℂ) 1

private def loop {Y : Type*} [TopologicalSpace Y] {u : ℂ → Y}
    (h : ContinuousOn u D) : C(Circle, Y) :=
  ⟨_, h.comp_continuous continuous_subtype_val
    (fun z => sphere_subset_closedBall z.prop)⟩

theorem psh {s : Set ℂ} {f g : ℂ → X} {r : ℂ → ℝ}
    (hc : Tester c) (hf : WHolo f s) (hg : WHolo g s) (hr : WHolo r s) :
    Subharmonic (fun z => c (f z) (g z) (r z)) s := by
  refine .of_le (hc.continuous.comp_continuousOn
    (hf.continuousOn.prodMk (hg.continuousOn.prodMk hr.continuousOn))) ?_
  intro a t ht ha
  let φ (z : ℂ) := a + (t : ℂ) * z
  have hm : MapsTo φ D s := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    apply ha
    unfold φ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le hz
  have hφ : ContinuousOn φ D ∧ DifferentiableOn ℂ φ (ball 0 1) := by
    constructor <;> unfold φ <;> fun_prop
  let u := loop (hf.continuousOn.comp hφ.1 hm)
  let v := loop (hg.continuousOn.comp hφ.1 hm)
  let w := loop (hr.continuousOn.comp hφ.1 hm)
  have h := hc.average u v w
  rw [hf.center φ hφ hm u (fun _ => rfl), hg.center φ hφ hm v (fun _ => rfl),
    hr.center φ hφ hm w (fun _ => rfl), show φ 0 = a by simp [φ]] at h
  rw [OAI.Analysis.Harmonic.avg_eq_integral]
  exact h

theorem sh {s : Set S} {f g : S → X} {r : S → ℝ}
    (hc : Tester c) (hf : WeakHarmonic f s) (hg : WeakHarmonic g s) (hr : WeakHarmonic r s) :
    SH (fun x => c (f x) (g x) (r x)) s :=
  fun t => hc.psh (hf t) (hg t) (hr t)

end Tester

variable {ι : Type} {P : ι → Port S} {a : ι → X} {u : S → X}

theorem Tester.broad [IsSurface S] [CompactSpace S] [Finite ι]
    (hc : Tester c) (hp : Legal P) (hu : Filled P a u) {B : ℝ}
    (ha : ∀ i j, c (a i) (a j) B ≤ 0)
    {x y : S} (hx : x ∈ bay P) (hy : y ∈ bay P) :
    c (u x) (u y) B ≤ 0 := by
  refine (hc.sh hu.weakHarmonic (.const (u y)) (.const B)).le_ocean hp
    (hc.continuous.comp (hu.continuous.prodMk (continuous_const.prodMk continuous_const)))
    (fun i z hz => ?_) x hx
  rw [hu.eq i hz]
  exact (hc.sh (.const _) hu.weakHarmonic (.const B)).le_ocean hp
    (hc.continuous.comp (continuous_const.prodMk (hu.continuous.prodMk continuous_const)))
    (fun j w hw => by rw [hu.eq j hw]; exact ha i j) y hy

/-! ### Unit strip -/

local notation "σ₁" => Complex.re ⁻¹' Icc 0 1

theorem strip_test {f : ℂ → ℝ} (hf : SH f σ₁)
    (hb : BddAbove (f '' σ₁))
    (h : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → f z ≤ 0)
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    f s ≤ 0 := by
  obtain ⟨b, hb⟩ := hb
  let C := max b 1
  have hc : 0 < C := one_pos.trans_le (le_max_right ..)
  by_contra! hp
  obtain ⟨g, cg, ag, eg, mg, d, hd, he⟩ := exists_strip hs (div_pos hp hc)
  have hh := (sh_iff_psh.mp hf).comp cg
    (by rwa [interior_closedBall _ one_ne_zero]) (fun z hz => mg z hz)
  have hm := hh.le_avg one_pos
  rw [Function.comp_apply, eg, OAI.Analysis.Harmonic.avg_eq_integral_one] at hm
  refine (lt_div_iff₀ hc |>.mp he).not_ge (hm.trans ?_)
  rw [← integral_mul_const]
  refine integral_mono (loop_integrable (hh.continuousOn.comp_continuous
    continuous_subtype_val (fun z => sphere_subset_closedBall z.prop)))
    (loop_integrable (d.continuous.mul continuous_const)) ?_
  intro z
  rcases or_assoc.mpr (hd z).2 with hz | hz
  · exact (h _ hz).trans (mul_nonneg (hd z).1.1 hc.le)
  · change f (g z) ≤ d z * C
    rw [hz, one_mul]
    exact (hb (mem_image_of_mem _ (show g z ∈ σ₁ from
      mg _ (sphere_subset_closedBall z.prop)))).trans (le_max_left ..)

theorem weakHarmonic_re {s : Set ℂ} {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f s) :
    WeakHarmonic (fun z => (f z).re) s :=
  weakHarmonic_iff_wHolo.mpr (real_wHolo_iff.mpr
    ⟨Complex.continuous_re.comp_continuousOn h.continuousOn,
      fun z hz => (h z (interior_subset hz)).harmonicAt_re⟩)

/-- Collar field lifted to the strip. -/
def band {Y : Type*} (w : ℝ) (f : ℝ → Circle → Y) (z : Circle) (q : ℂ) : Y :=
  f (w * q.re) (z * Circle.exp (w * q.im))

/-- W map on the collar of log width w. -/
structure CollarComparison (w : ℝ) (f : ℝ → Circle → X) : Prop where
  weakHarmonic (z : Circle) : WeakHarmonic (band w f z) σ₁
  bound : ∃ k, IsCompact k ∧ ∀ z, MapsTo (band w f z) σ₁ k

variable {w : ℝ} {f g : ℝ → Circle → X}

theorem lining_const (w : ℝ) (x : X) : CollarComparison w (fun _ _ => x) :=
  ⟨fun _ => WeakHarmonic.const _, _, isCompact_singleton (x := x),
    fun _ _ _ => mem_singleton _⟩

theorem CollarComparison.map {Y : Type*} [MetricSpace Y] [WSpace Y]
    {F : X → Y} (hf : CollarComparison w f) (h : WMap F) :
    CollarComparison w (fun t z => F (f t z)) := by
  obtain ⟨k, hk, hm⟩ := hf.bound
  exact ⟨fun z => (hf.weakHarmonic z).map h, _,
    hk.image h.continuous, fun z _ hx => mem_image_of_mem _ (hm z hx)⟩

private theorem wmul (hw : 0 < w) {q : ℂ} (hq : q ∈ σ₁) : w * q.re ≤ w :=
  mul_le_of_le_one_right hw.le hq.2

theorem Filled.lining [DiskSpace X] [IsSurface S] [CompactSpace S]
    (hu : Filled P a u) {i : ι} (h : Width P i w) :
    CollarComparison w (fun t z => u ((P i).read t z)) := by
  refine ⟨fun z => ?_, _, isCompact_range hu.continuous, fun _ _ _ => mem_range_self _⟩
  let p := P i
  let F := band w p.offset z
  have e : F = fun q => p.radius * (z : ℂ) * Complex.exp (w * q) := by
    funext q
    simp only [F, band, Port.offset, Port.radius_add, Complex.ofReal_mul, Complex.ofReal_exp,
      Circle.coe_mul, Circle.coe_exp]
    have et : (w : ℂ) * q = w * q.re + w * q.im * Complex.I := by
      rw [mul_assoc, ← mul_add, Complex.re_add_im]
    rw [et, Complex.exp_add]
    ring
  have hm : MapsTo F σ₁ p.tile.source := by
    intro q hq
    exact (p.sound_mono h.sound (wmul h.pos hq)).offset_source _
  have hol (q) (hq : q ∈ σ₁) : HolAt (p.tile ∘ F) q :=
    (p.tile.hol (hm hq)).comp q (holAt_iff_analyticAt.mpr (by rw [e]; fun_prop))
  change WeakHarmonic (u ∘ (p.tile ∘ F)) σ₁
  refine WeakHarmonic.of_interior (hu.continuous.comp_continuousOn
    (fun q hq => (hol q hq).continuousAt.continuousWithinAt))
    (hu.weakHarmonic.comp_hol (fun q hq => hol q (interior_subset hq)) ?_)
  rw [← Complex.isOpenMap_re.preimage_interior_eq_interior_preimage Complex.continuous_re,
    interior_Icc]
  exact fun q hq => h.read_ocean ⟨mul_pos h.pos hq.1, mul_lt_of_lt_one_right h.pos hq.2⟩ _

omit [MetricSpace X] [WSpace X] in
private theorem band_real (hw : 0 < w) (s : ℝ) (z : Circle) :
    band w f z ((s / w : ℝ) : ℂ) = f s z := by
  simp [band, mul_div_cancel₀ _ hw.ne']

theorem Tester.trim (hc : Tester c) (hw : 0 < w)
    (hf : CollarComparison w f) (hg : CollarComparison w g) (z y : Circle)
    {L R : ℝ}
    (h0 : ∀ j, c (f 0 (z * j)) (g 0 (y * j)) L ≤ 0)
    (h1 : ∀ j, c (f w (z * j)) (g w (y * j)) R ≤ 0)
    {s : ℝ} (hs : s ∈ Icc 0 w) :
    c (f s z) (g s y) (L + (R - L) * (s / w)) ≤ 0 := by
  let a : ℝ → ℝ := fun x => L + (R-L)*x
  have hr : WeakHarmonic (fun q => a q.re) σ₁ :=
    (WeakHarmonic.const _).add ((weakHarmonic_re (f := id) fun _ _ => analyticAt_id).mul _)
  have h := hc.sh (hf.weakHarmonic z) (hg.weakHarmonic y) hr
  have ht : s / w ∈ Icc 0 1 := ⟨div_nonneg hs.1 hw.le, (div_le_one hw).mpr hs.2⟩
  rw [← band_real hw (f := f), ← band_real hw (f := g)]
  suffices hh : c (band w f z ↑(s/w:ℝ)) (band w g y ↑(s/w:ℝ)) (a (↑(s/w:ℝ) : ℂ).re) ≤ 0 by
    simpa using hh
  refine strip_test h ?_ ?_ ht
  · obtain ⟨k, hk, mk⟩ := hf.bound
    obtain ⟨l, hl, ml⟩ := hg.bound
    have ha : IsCompact (a '' Icc 0 1) := isCompact_Icc.image (by unfold a; fun_prop)
    apply ((hk.prod (hl.prod ha)).image hc.continuous).bddAbove.mono
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨(_, _, _), ⟨mk z hq, ml y hq, mem_image_of_mem _ (show q.re ∈ Icc (0:ℝ) 1 from hq)⟩, rfl⟩
  · rintro q (e | e)
    · simpa [band, a, e] using h0 (Circle.exp (w*q.im))
    · simpa [band, a, e] using h1 (Circle.exp (w*q.im))

theorem Tester.begins [IsSurface S] [CompactSpace S] [Finite ι] [DiskSpace X]
    (hc : Tester c) (hp : Legal P) (hu : Filled P a u) {B : ℝ}
    (ha : ∀ i j, c (a i) (a j) B ≤ 0)
    {i : ι} (hw : Width P i w) {s : ℝ} (hs : s ∈ Icc 0 w) (z : Circle) :
    c (a i) (u ((P i).read s z)) (B * (s / w)) ≤ 0 := by
  rw [show B * (s / w) = 0 + (B - 0) * (s / w) by ring]
  refine hc.trim hw.pos (lining_const w (a i)) (hu.lining hw) z z
    (fun j => ?_) (fun j => ?_) hs
  · rw [hu.eq i ((P i).read_zero_mem _)]
    exact hc.self _
  · have := hc.broad hp hu ha (mem_bay_center P i) (hw.read_bay le_rfl (z * j))
    rwa [hu.eq i (P i).center_mem_disk] at this

theorem lining_dist (hw : 0 < w) (hf : CollarComparison w f) (hg : CollarComparison w g)
    (he : ∀ z, f 0 z = g 0 z)
    {M : ℝ} (hM : ∀ z, dist (f w z) (g w z) ≤ M)
    {s : ℝ} (hs : s ∈ Icc 0 w) (z : Circle) :
    dist (f s z) (g s z) ≤ M * (s / w) := by
  simpa using Tester.distance.trim hw hf hg z z (L := 0) (R := M)
    (by simp [he]) (fun _ => sub_nonpos.mpr (hM _)) hs

theorem spin_isometry (x y z : Circle) :
    dist (x*z) (y*z) = dist x y := by
  change dist ((x*z : Circle) : ℂ) ((y*z : Circle) : ℂ) = dist (x : ℂ) (y : ℂ)
  simp [dist_eq_norm, ← sub_mul]

-- Cf. also Schanuel.Window.DFT, distance on the circle.
theorem dist_spin (x : Circle) (t : ℝ) :
    dist (x * Circle.exp t) x ≤ |t| := by
  rw [show dist (x * Circle.exp t) x = _ from
      by simpa [mul_comm _ x] using spin_isometry (Circle.exp t) 1 x]
  change dist ((Circle.exp t) : ℂ) ((1 : Circle) : ℂ) ≤ _
  rw [Circle.coe_exp, Circle.coe_one, dist_eq_norm, mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private def shield (q : ℂ) : ℝ := q.re - (1/2)*(q*q).re

private theorem shield_weakHarmonic : WeakHarmonic shield σ₁ :=
  (weakHarmonic_re (f := id) (fun _ _ => analyticAt_id)).sub
    ((weakHarmonic_re (f := fun z => z*z) (fun _ _ => analyticAt_id.mul analyticAt_id)).mul _)

private theorem shield_nonneg {q : ℂ} (hq : q ∈ σ₁) : 0 ≤ shield q := by
  rw [shield, Complex.mul_re]
  nlinarith [hq.1, hq.2]

theorem CollarComparison.tracks [Space X] (hf : CollarComparison w f) (hw : 0 < w)
    {b : X} (he : ∀ z, f 0 z = b)
    {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ y z, dist (f w y) (f w z) ≤ L * dist y z)
    {s : ℝ} (hs : s ∈ Icc 0 w) (z : Circle) :
    dist (f s z) (chord b (f w z) (step (s / w))) ≤ L * s := by
  let g (q : ℂ) := chord b (f w z) (step q.re)
  have hg : WeakHarmonic g σ₁ :=
    (weakHarmonic_re (f := id) (fun _ _ => analyticAt_id)).chord _ _ (fun _ h => h)
  let D := fun q => dist (band w f z q) (g q) - (L * w) * shield q
  have hd : SH D σ₁ :=
    ((hf.weakHarmonic z).sh_dist hg).sub (shield_weakHarmonic.mul _)
  have hd' : BddAbove (D '' σ₁) := by
    obtain ⟨k, hk, mk⟩ := hf.bound
    obtain ⟨B, hB⟩ := ((hk.prod (isCompact_range
      (show Continuous (chord b (f w z)) by fun_prop))).image continuous_dist).bddAbove
    refine ⟨B, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    refine (sub_le_self _ (mul_nonneg (by positivity) (shield_nonneg hq))).trans ?_
    exact hB ⟨(_, _), ⟨mk z hq, ⟨step q.re, rfl⟩⟩, rfl⟩
  have bd (q : ℂ) (hq : q.re = 0 ∨ q.re = 1) : D q ≤ 0 := by
    unfold D band g
    rw [sub_nonpos]
    rcases hq with he' | he'
    · rw [he', mul_zero, he]; simp
      exact mul_nonneg (by positivity) (shield_nonneg (by rw [mem_preimage, he']; exact left_mem_Icc.mpr zero_le_one))
    · rw [he', mul_one, step_one, chord_one, mul_assoc]
      refine (h _ _).trans (mul_le_mul_of_nonneg_left ((dist_spin ..).trans ?_) hL)
      rw [abs_mul, abs_of_pos hw, shield, Complex.mul_re, he']
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [sq_abs q.im, sq_nonneg (|q.im|-1)]) hw.le
  have hh := sub_nonpos.mp (strip_test hd hd' bd
    (show s / w ∈ Icc 0 1 from ⟨div_nonneg hs.1 hw.le, (div_le_one hw).mpr hs.2⟩))
  unfold g at hh
  rw [band_real hw, Complex.ofReal_re] at hh
  refine hh.trans ?_
  conv_rhs => rw [← mul_div_cancel₀ s hw.ne', ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [shield, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
