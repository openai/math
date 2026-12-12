module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Flats
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.FluxUniqueness
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BoundaryLossProfiles
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Busemann

/-!
# Coating the glaze

Disk geometry for *Arithmetic estimates* §C.4.

The center identity on a chord comes right from prior IteratedPeriods work
(`wCenter_on_chord`). Disk action and the heart of the parallel-set
arguments (including varying shifts) are also already available
(`CAT` of PeriodRelations, especially `Disk` and `WRay`). Includes checking
that the splitting matches the geometric definition by parallel
lines. Flats follow by repeated shifts in coordinate directions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

local notation "B" => ball (0 : ℂ) 1
local notation "D" => closedBall (0 : ℂ) 1

variable {X : Type*} [MetricSpace X]

private theorem cir (z : Circle) : (z : ℂ) ∈ D :=
  sphere_subset_closedBall z.prop

section
variable [WSpace X] [Space X]

theorem center_chord (x y : X) (s : C(Circle, ℝ)) (hs : ∀ z, s z ∈ I)
    (u : C(Circle, X)) (hu : ∀ z, u z = chord x y (step (s z))) :
    wCenter u = chord x y (step (wCenter s)) := by
  have h : wCenter s ∈ I := by
    rw [real_wCenter]
    refine ⟨integral_nonneg (fun z => (hs z).1), ?_⟩
    simpa using integral_mono (loop_integrable s.continuous) (integrable_const (1 : ℝ))
      (fun z => (hs z).2)
  refine OAI.NumberTheory.Transcendence.IteratedPeriods.wCenter_eq_chord_of_mean_eq x y ⟨fun z => step (s z), by fun_prop⟩ _ ?_ _ hu
  rw [coe_step h, real_wCenter]
  simp only [ContinuousMap.coe_mk, coe_step (hs _)]

theorem wholo_chord (x y : X) {s : Set ℂ} {f : ℂ → ℝ}
    (hf : WHolo f s) (hi : MapsTo f s I) :
    WHolo (fun z => chord x y (step (f z))) s where
  continuousOn :=
    (show Continuous (fun t => chord x y (step t)) by fun_prop).comp_continuousOn hf.continuousOn
  center φ hφ h u hu := by
    let c : C(Circle, ℝ) := ⟨fun z => f (φ z),
      (hf.continuousOn.comp hφ.1 h).comp_continuous continuous_subtype_val cir⟩
    have hc (z : Circle) : c z ∈ I := hi (h (cir z))
    rw [center_chord x y c hc u hu, hf.center φ hφ h c (fun _ => rfl)]

theorem WeakHarmonic.chord (x y : X) {s : Set S} {f : S → ℝ}
    (hf : WeakHarmonic f s) (hi : MapsTo f s I) :
    WeakHarmonic (fun z => CAT.chord x y (step (f z))) s :=
  fun t => wholo_chord x y (hf t) (fun _ h => hi h.2)
end

theorem weakHarmonic_log {s : Set ℂ} (h : ∀ z ∈ s, z ≠ 0) :
    WeakHarmonic (fun z => Real.log ‖z‖) s := by
  have ha : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖z‖) s :=
    fun _ hz => analyticAt_id.harmonicAt_log_norm (h _ hz)
  rw [weakHarmonic_iff_wHolo, real_wHolo_iff]
  exact ⟨ha.continuousOn, fun z hz => ha z (interior_subset hz)⟩

theorem sh_annulus {f : ℂ → ℝ} {r R : ℝ} (hr : 0 < r)
    (hf : SH f {z | ‖z‖ ∈ Icc r R})
    (hi : ∀ z, ‖z‖ = r → f z ≤ 0) (ho : ∀ z, ‖z‖ = R → f z ≤ 0) :
    ∀ z, ‖z‖ ∈ Icc r R → f z ≤ 0 := by
  have hg : Subharmonic f (closedBall 0 R \ ball 0 r) :=
    (sh_iff_psh.mp hf).mono (by simp [subset_def]; tauto)
  intro z hz
  simpa using hg.three_circles hr 0 0 0 (by simpa using hi) (by simpa using ho)
    z (by simpa using hz.symm)

theorem move_bound {k : Set ℂ} (hk : IsCompact k) (h : k ⊆ B) :
    ∃ C : ℝ≥0, ∀ x ∈ k, ∀ y ∈ k, ∀ z ∈ D,
      dist (discMove x z) (discMove y z) ≤ C * dist x y := by
  have hl : LocallyLipschitzOn (k ×ˢ D) (fun p => discMove p.1 p.2) := by
    intro p hp
    have hd : ContDiffAt ℝ 1 (fun p : ℂ × ℂ => discMove p.1 p.2) p := by
      unfold discMove discSwap
      apply AnalyticAt.contDiffAt
      have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).analyticAt p
      have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).analyticAt p
      apply AnalyticAt.div
      · exact h1.sub h2.neg
      · exact analyticAt_const.sub
          (((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp h1).mul h2.neg)
      · exact OAI.Analysis.Harmonic.discSwap.denom (h hp.1) (by simpa using hp.2)
    obtain ⟨C,t,ht,hC⟩ := hd.exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,hC⟩
  obtain ⟨C,hC⟩ := hl.exists_lipschitzOnWith_of_compact (hk.prod (isCompact_closedBall ..))
  refine ⟨C, fun x hx y hy z hz => ?_⟩
  simpa [Prod.dist_eq] using hC.dist_le_mul _ (mk_mem_prod hx hz) _ (mk_mem_prod hy hz)

theorem diskSelfMaps (k : Set ℂ) (hk : IsCompact k) (h : k ⊆ B) :
    ∃ C : ℝ, ∀ x ∈ k, ∀ y ∈ k, ∃ f g, MetricFlow f ∧ MetricFlow g ∧ InvOn f g D D ∧
      f x = y ∧ ∀ z ∈ D, dist (f z) z ≤ C * dist x y := by
  obtain ⟨C,hC⟩ := move_bound hk h
  let f := fun x y => discMove y ∘ discMove (-x)
  have neg {x} (hx : x ∈ k) : -x ∈ B := by simpa using h hx
  have gl {x y} (hx : x ∈ k) (hy : y ∈ k) : MetricFlow (f x y) :=
    ⟨(OAI.Analysis.Harmonic.discMove.analytic (h hy)).comp (OAI.Analysis.Harmonic.discMove.analytic (neg hx))
       (OAI.Analysis.Harmonic.discMove.maps_closedBall (neg hx)),
      (OAI.Analysis.Harmonic.discMove.maps_closedBall (h hy)).comp (OAI.Analysis.Harmonic.discMove.maps_closedBall (neg hx)),
      (OAI.Analysis.Harmonic.discMove.maps_ball (h hy)).comp (OAI.Analysis.Harmonic.discMove.maps_ball (neg hx))⟩
  have can {x z} (hx : x ∈ k) (hz : z ∈ D) : discMove x (discMove (-x) z) = z := by
    simpa using OAI.Analysis.Harmonic.discMove.inv (neg hx) hz
  have inv {x y} (hx : x ∈ k) (hy : y ∈ k) : LeftInvOn (f y x) (f x y) D := by
    intro z hz
    simp only [f, Function.comp_apply]
    rw [OAI.Analysis.Harmonic.discMove.inv (h hy) (OAI.Analysis.Harmonic.discMove.maps_closedBall (neg hx) hz), can hx hz]
  refine ⟨C, fun x hx y hy => ⟨f x y, f y x, gl hx hy, gl hy hx,
    ⟨inv hy hx, inv hx hy⟩, ?_, ?_⟩⟩
  · have h0 : discMove (-x) x = 0 := by
      simpa using OAI.Analysis.Harmonic.discMove.inv (h hx) (mem_closedBall_self zero_le_one)
    simp [f, h0]
  · intro z hz
    have hxy := hC x hx y hy _ (OAI.Analysis.Harmonic.discMove.maps_closedBall (neg hx) hz)
    rw [can hx hz, dist_comm] at hxy
    exact hxy

theorem locallyLipschitz_disk [WSpace X] (u : C(Circle, X)) {L : ℝ≥0} (hu : LipschitzWith L u) :
    LocallyLipschitzOn B (CAT.fill u) := by
  intro z hz
  obtain ⟨k,hk,hz',hk'⟩ := exists_compact_subset isOpen_ball hz
  obtain ⟨C,hC⟩ := move_bound hk hk'
  refine ⟨L * C, k, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz'),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [fill_eq (hk' hx), fill_eq (hk' hy)]
  refine (lipschitz_wCenter.dist_le_mul _ _).trans ?_
  simp only [NNReal.coe_one, one_mul, NNReal.coe_mul, mul_assoc]
  refine (ContinuousMap.dist_le (by positivity)).mpr fun z => ?_
  exact (hu.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (hC x hx y hy _ (cir z)) L.coe_nonneg)

section
variable [Space X] [CompleteSpace X]

private theorem travels (r : Ray X) (hr : r.speed = 1)
    {f : ℝ → X} (hf : Isometry f)
    {C : ℝ} (h : ∀ t : ℝ≥0, dist (f t) (r t) ≤ C) (s : ℝ) (u : ℝ≥0) :
    f (s + u) = r.flow u (f s) := by
  have hd : dist (f s) (f (s + u)) = u := by simp [hf.dist_eq]
  apply r.eq_flow (by rw [hd, hr, mul_one])
  rw [hr, one_pow, mul_one]
  by_contra! hno
  have hp : 0 < 2 * (r.bus (f (s + u)) - r.bus (f s) + u) := by linarith
  have large (a : ℝ) : ∃ t : ℝ≥0, a < (t : ℝ) := by
    exact ⟨⟨|a| + 1, by positivity⟩, show a < |a| + 1 by linarith [le_abs_self a]⟩
  obtain ⟨t, ht⟩ := large
    ((dist (f s) (r 0)^2 + (s + (u:ℝ))^2 - s^2 + 2 * u * C) /
     (2 * (r.bus (f (s + u)) - r.bus (f s) + u)))
  rw [div_lt_iff₀ hp] at ht
  have H := cross_le (f (s + u)) (f s) (f t) (r t)
  rw [dist_comm _ (f s), hd, cross, hf.dist_eq, hf.dist_eq] at H
  simp only [Real.dist_eq, sq_abs] at H
  apply lt_irrefl (0:ℝ)
  linear_combination 2 * H + ht + r.dist_sq_upper (f s) t
    + r.dist_sq_lower (f (s + u)) t + 2 * (u:ℝ) * h t

/-- A line at bounded distance follows the translations. -/
theorem shift_of_bounded (l : Line X) (hl : l.speed = 1)
    {f : ℝ → X} (hf : Isometry f) {C : ℝ} (h : ∀ t, dist (f t) (l t) ≤ C)
    (s t : ℝ) :
    l.shift t (f s) = f (s + t) := by
  rcases le_total 0 t with ht | ht
  · let u : ℝ≥0 := ⟨t,ht⟩
    rw [show t = (u:ℝ) from rfl, l.shift_pos]
    exact (travels l.pos hl hf (fun _ => h _) s u).symm
  · let u : ℝ≥0 := ⟨-t, neg_nonneg.mpr ht⟩
    rw [show t = -(u:ℝ) from (neg_neg _).symm, l.shift_neg]
    have H := travels l.neg hl (hf.comp isometry_neg) (fun _ => h _) (-s) u
    simpa only [Function.comp_apply, neg_add, neg_neg] using H.symm

theorem parallel_of_bounded (l : Line X) (hl : l.speed = 1)
    {f : ℝ → X} (hf : Isometry f) {C : ℝ} (h : ∀ t, dist (f t) (l t) ≤ C) :
    f 0 ∈ l.parallel := by
  rw [l.mem_parallel_iff_return zero_lt_one]
  simp [shift_of_bounded l hl hf h]

variable [WSpace X]

private theorem across_center (l : Line X)
    (u : C(Circle, X)) (hu : ∀ z, u z ∈ l.parallel)
    (w : C(Circle, X)) (hw : ∀ z, across l (u z) = w z) :
    across l (wCenter u) = wCenter w := by
  unfold across
  rw [l.bus_wCenter hu]
  exact (l.shift_wCenter hu (by fun_prop) (fun z => (hw z).symm)).symm

variable [DiskSpace X]

omit [Space X] [CompleteSpace X] in
private theorem bus_disk (r : Ray X) (u : C(Circle, X)) :
    Subharmonic (r.bus ∘ CAT.fill u) D :=
  (wholo_fill u).psh r.continuous_bus r.bus_wCenter

theorem rails (l : Line X) (hl : l.speed = 1) : ParallelSplitting l where
  line_iff x := by
    constructor
    · intro hx
      refine ⟨fun t => l.shift t x, isometry_iff_dist_eq.mpr (fun s t => ?_), by simp,
        dist x (l 0), fun t => ?_⟩
      · rw [l.dist_shift_time hx, hl, mul_one]
      · simpa using (l.dist_shift_shift hx (l.mem_parallel 0) t).le
    · rintro ⟨f,hf,rfl,_,h⟩
      exact parallel_of_bounded l hl hf h
  base t := by simp [across, hl]
  zero hx := ⟨l.shift_mem hx _, by simp [across, l.bus_shift hx, hl]⟩
  dist_sq {x y} hx hy := by
    unfold across
    conv_rhs =>
      lhs
      rw [l.dist_shift_sq hx (l.shift_mem hy _), l.bus_shift hy,
        dist_comm, l.dist_shift_sq hy hx, dist_comm y x, hl]
    ring
  onto {x} hx hz t := by
    refine ⟨l.shift (-t) x, l.shift_mem hx _, ?_, ?_⟩
    · simp [across, ← l.shift_add hx, l.bus_shift hx, hz, hl]
    · simp [l.bus_shift hx, hz, hl]
  subharmonic u := ⟨bus_disk _ u, bus_disk _ u⟩
  filled {u} hu := by
    have h := (closed_iff_disk _).mp l.wClosed_parallel u hu
    refine ⟨h, ?_⟩
    rw [weakHarmonic_iff_wHolo, real_wHolo_iff_psh]
    refine ⟨bus_disk _ u, (bus_disk l.neg u).congr fun z hz => ?_⟩
    exact neg_eq_of_add_eq_zero_right (h hz)
  same {u v} hu hv h z hz := by
    rcases disk_cases hz with hz | ⟨w,rfl⟩
    · let u' := u.comp (OAI.Analysis.Harmonic.discMove.circle z hz)
      let w : C(Circle, X) := ⟨fun z => across l (u' z),
        l.continuous_shift.comp ((l.pos.continuous_bus.comp u'.continuous).prodMk u'.continuous)⟩
      rw [Function.comp_apply, Function.comp_apply, fill_eq hz, fill_eq hz,
          across_center l u' (fun z => hu _) w (fun _ => rfl)]
      exact (across_center l (v.comp (OAI.Analysis.Harmonic.discMove.circle z hz)) (fun z => hv _) w (fun z => (h _).symm)).symm
    · simpa using h w
end

section
variable [WSpace X] [Space X] [CompleteSpace X]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [WSpace X] in
private theorem axis {e : V → X} (he : Isometry e) {v : V} (hv : ‖v‖ = 1) :
    ∃ l : Line X, ∀ x,
      e x ∈ l.parallel ∧ ∀ t : ℝ, l.shift t (e x) = e (x + t • v) := by
  let l : Line X := {
    path := fun t => e (t • v)
    speed := 1
    dist_eq := by
      intro s t
      rw [he.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, hv, dist_eq_norm]
  }
  refine ⟨l, fun x => ?_⟩
  let f := fun t : ℝ => e (x + t • v)
  have hf : Isometry f := by
    apply isometry_iff_dist_eq.mpr
    intro s t
    dsimp [f]
    rw [he.dist_eq, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, dist_eq_norm]
  have h (t) : dist (f t) (l t) ≤ ‖x‖ := by
    simp [f, l, he.dist_eq, dist_eq_norm]
  rw [show e x = f 0 by simp [f]]
  exact ⟨parallel_of_bounded l rfl hf h, fun t => by rw [shift_of_bounded l rfl hf h, zero_add]⟩

variable {d : Type*} [Fintype d]

theorem center_flat {e : EuclideanSpace ℝ d → X} (he : Isometry e)
    (u : d → C(Circle, ℝ)) (v : C(Circle, X))
    (hv : ∀ z, v z = e (WithLp.toLp 2 (fun i => u i z))) :
    wCenter v = e (WithLp.toLp 2 (fun i => wCenter (u i))) := by
  classical
  let pick (s : Finset d) (x : d → ℝ) : EuclideanSpace ℝ d :=
    WithLp.toLp 2 (fun i => if i ∈ s then x i else 0)
  let q (z : Circle) (i : d) := u i z
  let a (i : d) := wCenter (u i)
  let p (s : Finset d) : C(Circle, X) :=
    ⟨fun z => e (pick s (q z)), he.continuous.comp (show Continuous (fun z => pick s (q z)) from by
      unfold pick
      apply (PiLp.continuous_toLp ..).comp
      exact continuous_pi (fun i => by dsimp [q]; split <;> fun_prop))⟩
  have full (x) : pick Finset.univ x = WithLp.toLp 2 x := by ext; simp [pick]
  rw [show v = p Finset.univ from ContinuousMap.ext (fun z => (hv z).trans (by simp [p,q,full]))]
  rw [← full]
  suffices ∀ s : Finset d, wCenter (p s) = e (pick s a) from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have zero (x) : pick ∅ x = 0 := by ext; simp [pick]
    rw [show p ∅ = ContinuousMap.const _ (e 0) from
      ContinuousMap.ext (fun z => by simp [p,zero]), wCenter_const, zero]
  | insert i s hi ih =>
    let w : EuclideanSpace ℝ d := PiLp.single 2 i 1
    obtain ⟨l,hl⟩ := axis he (v := w) (by simp [w])
    have ins (x : d → ℝ) :
        e (pick (insert i s) x) = l.shift (x i) (e (pick s x)) := by
      rw [(hl _).2]; congr 1; ext j
      by_cases h : j = i <;> simp [pick, w, h, hi]
    conv_rhs => rw [ins a, ← ih]
    rw [show a i = _ from real_wCenter (u i)]
    exact l.shift_wCenter (u := p s) (v := p (insert i s))
      (fun z => (hl _).1) (u i).continuous (fun z => ins (q z))

theorem WeakHarmonic.flat {e : EuclideanSpace ℝ d → X} (he : Isometry e)
    {s : Set S} {f : d → S → ℝ} (hf : ∀ i, WeakHarmonic (f i) s) :
    WeakHarmonic (fun z => e (WithLp.toLp 2 (fun i => f i z))) s := by
  intro t
  refine ⟨he.continuous.comp_continuousOn
    ((PiLp.continuous_toLp ..).comp_continuousOn
      (continuousOn_pi.mpr (fun i => (hf i t).continuousOn))), ?_⟩
  intro φ hφ h u hu
  let b (i : d) : C(Circle, ℝ) := ⟨fun z => f i (t (φ z)),
    ((hf i t).continuousOn.comp hφ.1 h).comp_continuous continuous_subtype_val cir⟩
  have hh (i : d) : wCenter (b i) = f i (t (φ 0)) :=
    (hf i t).center φ hφ h (b i) (fun _ => rfl)
  rw [center_flat he b u hu]
  simp_rw [hh]
  rfl

end

private theorem glaze [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X] : FilteredBounds X where
  lip := locallyLipschitz_disk
  rail := rails
  chordal x y _ _ hf hi := hf.chord x y hi
  annulus x y r R hr hR := by
    intro A t path ok
    have hl : WeakHarmonic t A := by
      have h : WeakHarmonic (fun z => Real.log ‖z‖) A :=
        weakHarmonic_log (fun z hz => norm_pos_iff.mp (hr.trans_le hz.1))
      simp_rw [t, div_eq_inv_mul]
      exact (h.sub (WeakHarmonic.const _)).mul _
    have hp := sub_pos.mpr (Real.log_lt_log hr hR)
    have hi : MapsTo t A I := fun z hz =>
      ⟨div_nonneg (sub_nonneg.mpr (Real.log_le_log hr hz.1)) hp.le,
        (div_le_one hp).mpr
          (sub_le_sub_right (Real.log_le_log (hr.trans_le hz.1) hz.2) _)⟩
    have he : ok path :=
      ⟨hl.chord x y hi, fun z h => by simp [path, t, h], fun z h => by simp [path, t, h, hp.ne']⟩
    refine ⟨hl, hi, he, fun u hu z hz => dist_le_zero.mp ?_⟩
    exact sh_annulus hr (hu.1.sh_dist he.1)
      (fun z h => by simp [hu.2.1 z h, he.2.1 z h])
      (fun z h => by simp [hu.2.2 z h, he.2.2 z h]) z hz
  flat {d} _ {e} he u {v} hv := by
    let b (i : d) : C(Circle, ℝ) :=
      ⟨fun z => u z i, (EuclideanSpace.proj i).continuous.comp u.continuous⟩
    let f (z : ℂ) := WithLp.toLp 2 (fun i => CAT.fill (b i) z)
    have hf (z : Circle) : f z = u z := by ext; simp [f]; rfl
    refine ⟨f, ?_, (fun i => weakHarmonic_fill (b i)), hf⟩
    have h : WeakHarmonic (e ∘ f) D := WeakHarmonic.flat he (fun i => weakHarmonic_fill (b i))
    rw [weakHarmonic_iff_wHolo] at h
    exact (h.eq_fill v (fun z => by simp [hf, hv])).symm

theorem flatFillingLaws.{u} : ThermalCalibrationLaw.{u} := ⟨diskSelfMaps, fun _ => glaze⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
