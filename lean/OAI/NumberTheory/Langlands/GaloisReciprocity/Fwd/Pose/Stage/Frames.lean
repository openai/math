module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Chart.Move
public import OAI.NumberTheory.Langlands.Meter.MulJoint
import OAI.NumberTheory.Langlands.MeterTensor
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Motion for a chart; horizontal poses, and marker anchoring from frames
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

namespace Chart

variable {d} (c : d.Chart) {t s : ℝ}

/-- A synchronized family of frames. Obtained later by splitting a scalar cocycle
and using the coherence on short triangles. -/
structure Frames where
  frame : ℝ → Meter d.seed.Cut d.Gauge
  relative {t s : ℝ} (ts : d.Short t s) :
    (c.move t s).HasMul ((frame t).push d.L₁) ((frame s).push d.L₂)

section Horizontal
variable [d.Stable]

private theorem lim_horizontal {A : d.R.Bundle}
    {x : ℕ → ℝ → A.Cut} (h : ∀ i, d.Horizontal A (x i))
    {y : ℝ → A.Cut} (k : ∀ r, Tendsto (fun i => x i r) atTop (𝓝 (y r))) :
    d.Horizontal A y := by
  have core : d.scalar.Core A (y 0) :=
    (d.action.closed A).mem_of_tendsto (k 0) (.of_forall fun i => (h i).core)
  refine ⟨core, fun r => ?_⟩
  have l := (k r).dist tendsto_const_nhds
    (b := d.scalar.act A (timeZ r) (y 0))
  simp_rw [← (h _).shift r, d.action.dist_act (h _).core core] at l
  symm
  simpa using tendsto_nhds_unique l ((k 0).dist tendsto_const_nhds)

/-- All pose events, translated along the line. -/
theorem horizontal_move (ts : d.Short t s) (E) :
    d.Horizontal d.duo (fun r => (c.move (t+r) (s+r)).cell E) := by
  have bot : d.Horizontal d.duo (fun _ => ⊥) := by
    simpa using c.horizontal ts (d.beads 0) MeasurableSet.empty
  have top : d.Horizontal d.duo (fun _ => ⊤) := by
    simpa using c.horizontal ts (d.beads 0) MeasurableSet.univ
  by_cases e : MeasurableSet E
  swap
  · simp_rw [Meter.cell_not_meas _ e]; exact bot
  simp_rw [(c.decoder_read (ts.shift _)).cell_eq e]
  let P (U) := d.Horizontal d.duo fun r => (c.code (ts.shift r)).cell U
  refine (Meter.event_induction Meter.generateFrom_pi_coords (fun U => P U ∧ P Uᶜ)
    ?_ ?_ ?_ ?_ ?_ _ (d.decoder_meas e)).1
  · rintro _ ⟨i,U,m,rfl⟩
    have base {V} (v : MeasurableSet V) : P ((· i) ⁻¹' V) := by
      unfold P
      simp_rw [← (c.code_read (ts.shift _) i).cell_eq v]
      exact c.horizontal ts _ v
    exact ⟨base m, base m.compl⟩
  · simpa only [P, compl_empty, Meter.cell_empty, Meter.cell_univ] using And.intro bot top
  · intro _ _ h
    simpa only [compl_compl] using h.symm
  · rintro a b ma mb ⟨x,y⟩ ⟨z,w⟩
    simp only [P, compl_union, Meter.cell_union _ ma mb, Meter.cell_inter _ ma.compl mb.compl]
    exact ⟨x.sup z,y.inf w⟩
  · intro u mu mono h
    have l (r) := (c.code (ts.shift r)).tendsto_cell_iUnion mu mono
    exact ⟨lim_horizontal (fun i => (h i).1) l, lim_horizontal (fun i => (h i).2) fun r =>
      Meter.tendsto_cell_compl _ mu (.iUnion mu) (l r)⟩

end Horizontal

end Chart

theorem seed_nontrivial : Nontrivial d.seed.Cut := by
  refine ⟨⊥,⊤,fun h => ?_⟩
  exact (d.rank_pos 0).ne' ((Sb.rk_top _).symm.trans ((congrArg rk h.symm).trans (Sb.rk_bot _)))

theorem eventually_short (t) : ∀ᶠ s in 𝓝 t, d.Short t s := by
  filter_upwards [Metric.ball_mem_nhds t d.g.pos] with s hs
  exact (Real.dist_eq _ _ ▸ Metric.mem_ball.mp hs : |s - t| < _).le

theorem short_induction {P : ℝ → Prop} (init : P 0)
    (step : ∀ t s, d.Short t s → P t → P s) (t) : P t := by
  have h : IsClopen {s | P s} := by
    apply And.symm
    refine ⟨isOpen_iff_mem_nhds.mpr fun s hs => ?_,
      isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun s hs => ?_⟩
    · exact (d.eventually_short s).mono fun r sr => step _ _ sr hs
    · exact (d.eventually_short s).mono fun r sr hr => hs (step _ _ sr.symm hr)
  exact (h.eq_univ ⟨0,init⟩).ge (mem_univ t)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (x : Meter d.seed.Cut Ω) (y : Meter d.seed.Cut Ω')

theorem duo_commute : (x.push d.L₁).Commute (y.push d.L₂) :=
  Meter.commute_onLeft_onRight x y (Sb.pair ..)

theorem duo_measure (j : (x.push d.L₁).Joint (y.push d.L₂)) :
    ((x.push d.L₁).prod (y.push d.L₂)).measure = x.measure.prod y.measure := by
  unfold L₁ L₂ up back at j ⊢
  rw [Meter.push_leftHom', Meter.push_rightHom'] at j ⊢
  exact Meter.measure_tensor j

namespace Chart.Frames

variable {d} {c : d.Chart} (f : c.Frames) {t s : ℝ}

theorem joint (t) : (f.frame t).Joint (d.tag t) := by
  have pos : 0 < d.L₁.scale := by rw [up_scale]; exact d.rank_pos 0
  exact Meter.Commute.joint ((Meter.commute_push_iff pos).mp <|
    (c.joint_tag₁ (d.short t)).commute.inv_left.hasMul_left
      (d.duo_commute _ _).symm (f.relative (d.short t)).inv_left)

abbrev marks (t) := (f.frame t).prod (d.tag t)

private theorem align (ts : d.Short t s) :
    ∀ᵐ p ∂(f.marks t).measure, ∀ᵐ q ∂(f.marks s).measure,
      d.turn p.1⁻¹ p.2 = d.turn q.1⁻¹ q.2 := by
  have j := (d.duo_commute (f.marks t) (f.marks s)).joint
  have v := j.left.trans ((f.joint t).left.push _)
  have w := j.right.trans ((f.joint s).left.push _)
  have x := j.left.trans ((f.joint t).right.push _)
  have y := j.right.trans ((f.joint s).right.push _)
  have e := (((f.relative ts).inv_right.read w v.inv).prod x).trans (c.marker ts)
  have ae := y.ae_eq e
  rw [d.duo_measure _ _ j] at ae
  filter_upwards [Measure.ae_ae_of_ae_prod ae] with p hp
  filter_upwards [hp] with q h
  change q.2 = _ at h
  rw [h,d.turn_mul,d.turn_inv]

/-- A common origin: every marker is the corresponding frame applied to this point. -/
theorem anchored :
    ∃ o, ∀ t, (f.frame t).Read (d.tag t) (fun g => d.turn g o) := by
  have := d.seed_nontrivial
  obtain ⟨p,hp⟩ := (f.align (d.short 0)).exists
  let o := d.turn p.1⁻¹ p.2
  have h : ∀ t, ∀ᵐ q ∂(f.marks t).measure, o = d.turn q.1⁻¹ q.2 := by
    refine d.short_induction hp ?_
    intro t s ts ht
    obtain ⟨x,a,b⟩ := (ht.and (f.align ts)).exists
    exact b.mono fun _ => a.trans
  refine ⟨o, fun t => ⟨(d.turn_cont.comp (continuous_id.prodMk continuous_const)).measurable,
    ((f.joint t).left.map ..).eq (f.joint t).right ?_⟩⟩
  filter_upwards [h t] with q hq
  rw [hq,d.turn_inv']

section Sense

/-- Sensor on a framed pair, selecting the two frames near a fixed gauge
(after adjusting the second by a right shift), while looking at one of
the countably many bead coordinates of the connector. -/
private def sensor (i : ℕ) (D : Set d.Gauge) (U : Set d.M) (s : ℝ) (a : d.Gauge) :=
  d.L₁ ((f.frame 0).cell D) ⊓ d.L₂ (((f.frame s).shift a⁻¹).cell D) ⊓ (c.bead 0 s i).cell U

private def readout (d : Stage) (i : ℕ) (p : (d.Gauge × d.Gauge) × d.Gauge) :=
  d.turn (p.1.2*p.2*p.1.1⁻¹) (d.beads i)

private theorem readout_continuous (d : Stage) (i) : Continuous (readout d i) :=
  have p : Continuous (fun p : (d.Gauge × d.Gauge) × d.Gauge =>
      (p.1.2 * p.2 * p.1.1⁻¹, d.beads i)) := by fun_prop
  have l := d.turn_cont.comp p
  l

private theorem sensor_bot {i} {D : Set d.Gauge} (hd : MeasurableSet D)
    {U : Set d.M} (hu : MeasurableSet U) (ts : d.Short 0 s) (a : d.Gauge) :
    f.sensor i D U s a = ⊥ ↔
    ((f.frame 0).measure.prod ((f.frame s).shift a⁻¹).measure)
      ((D ×ˢ D) ∩ ((fun p => readout d i (p,a)) ⁻¹' U)) = 0 := by
  have j := (d.duo_commute (f.frame 0) ((f.frame s).shift a⁻¹)).joint
  have r := j.right.shift a
  rw [← Meter.push_shift, Meter.shift_shift, inv_mul_cancel, Meter.shift_one] at r
  have sense := ((f.relative ts).inv_right.read r j.left.inv).trans (c.move_read ts i)
  unfold readout
  rw [← d.duo_measure _ _ j,
    ← Meter.cell_eq_bot_iff _ ((hd.prod hd).inter (sense.measurable hu)),
    Meter.cell_inter _ (hd.prod hd) (sense.measurable hu), ← sense.cell_eq hu,
    j.cell_prod hd hd]
  rfl

variable {ι : Type*} {l : Filter ι} {w : ι → ℝ} {a : ι → d.Gauge}

attribute [local instance] RankMetric.topologicalLattice in
private theorem sensor_tendsto (hw : Tendsto w l (𝓝 0)) (i) {D : Set d.Gauge}
    (h : Tendsto (fun n => ((f.frame (w n)).shift (a n)⁻¹).cell D) l
      (𝓝 ((f.frame 0).cell D))) {U : Set d.M} (hu : MeasurableSet U) :
    Tendsto (fun n => f.sensor i D U (w n) (a n)) l (𝓝 (f.sensor i D U 0 1)) := by
  unfold sensor
  rw [inv_one,Meter.shift_one]
  have v := (d.L₂.continuous.tendsto _).comp h
  refine (tendsto_const_nhds.inf_nhds v).inf_nhds ?_
  have cw := (c.continuousOn (d.beads i) hu) (0,0) (d.short _)
  exact cw.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.prodMk_nhds hw,hw.eventually (d.eventually_short _)⟩)

/-- Frame shifts are controlled by joint continuity of connector beads at
the origin and cell continuity of the shifted frames themselves. -/
theorem shifts_small (hw : Tendsto w l (𝓝 0))
    (h : ∀ D, Tendsto (fun n => ((f.frame (w n)).shift (a n)⁻¹).cell D) l
      (𝓝 ((f.frame 0).cell D))) : Tendsto a l (𝓝 1) := by
  have := d.seed_nontrivial
  obtain ⟨g,hg⟩ := Measure.nonempty_support (NeZero.ne (f.frame 0).measure)
  apply tendsto_nhds_of_unique_mapClusterPt
  intro b hb
  apply mul_left_cancel (a := g)
  apply mul_right_cancel (b := g⁻¹)
  symm
  apply d.gauge_beads_ext
  intro i
  change readout d i ((g,g),1) = readout d i ((g,g),b)
  by_contra ne
  obtain ⟨U,V,oU,oV,u,v,dj⟩ := t2_separation ne
  have into := ((readout_continuous d i).comp
    (continuous_id.prodMk continuous_const)).continuousAt (x := (g,g)) (oU.mem_nhds u)
  obtain ⟨S,s,T,t,out⟩ := mem_nhds_prod_iff.mp <|
    (readout_continuous d i).continuousAt (oV.mem_nhds v)
  obtain ⟨A,ag,B,bg,sub⟩ := mem_nhds_prod_iff.mp (inter_mem into s)
  obtain ⟨D,subD,oD,gd⟩ := mem_nhds_iff.mp (inter_mem ag bg)
  have dd := (prod_mono (subD.trans inter_subset_left) (subD.trans inter_subset_right)).trans sub
  have bot : f.sensor i D U 0 1 = ⊥ := by
    apply isClosed_singleton.mem_of_frequently_of_tendsto _ (f.sensor_tendsto hw _ (h D) oU.measurableSet)
    refine ((hb.frequently t).and_eventually (hw.eventually (d.eventually_short 0))).mono ?_
    rintro n ⟨an,wn⟩
    apply (f.sensor_bot oD.measurableSet oU.measurableSet wn _).mpr
    rw [show (_ ∩ _) = (∅ : Set (d.Gauge × d.Gauge)) from ?_, measure_empty]
    exact eq_empty_iff_forall_notMem.mpr fun p hp =>
      disjoint_left.mp dj hp.2 (@out (p,a n) ⟨(dd hp.1).2,an⟩)
  simp only [Function.comp_def,id_eq] at dd
  rw [f.sensor_bot oD.measurableSet oU.measurableSet (d.short _),
    inter_eq_self_of_subset_left (fun p hp => (dd hp).1), inv_one, Meter.shift_one,
    Measure.prod_prod] at bot
  have pos := (Measure.mem_support_iff_forall _).mp hg D (oD.mem_nhds gd)
  exact (mul_ne_zero pos.ne' pos.ne') bot

end Sense

end Chart.Frames

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
