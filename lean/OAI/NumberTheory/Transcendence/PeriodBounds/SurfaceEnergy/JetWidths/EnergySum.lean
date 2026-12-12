module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.VaryingRadii
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Submean
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskGeometry
import OAI.Analysis.Harmonic.Convexity


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit Filter JetCost
open scoped Topology Kronecker

open Disk MeasureTheory Matrix
open scoped unitInterval

universe u
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {ι J : Type} {s : MeromorphicJets.Seed S J} {P : J → Port S}
  {W : Env ι} {X : ThermalReg W.thermalScale} {n : ι → ℕ+} {M r D : ℝ}
  {Y : Type u} [MetricSpace Y] [WSpace Y]

section
variable [Fintype J] [DecidableEq J] [Nonempty J]

/-! ## Averaging and convexity -/

lemma gleam_cash (h : MeromorphicJets.Current s P) (hn : Span W.thermalScale n M)
    (X : ThermalReg W.thermalScale) {e : ℂ → J → ℂ} (he : ∀ j, Differentiable ℂ (fun z => e z j)) :
    Gleam (letter X J n) (letter X J n)
      (fun m => cash s P X n (fun b => e (m.arg b))) := by
  obtain ⟨_,hr⟩ := current_decay h
  have aims (m : Menu W.U) :
      RealPartLimit W.thermalScale (fun b => e (m.arg b)) (fun j => (e m.loc j).re) :=
    tendsto_pi_nhds.mpr fun j =>
      (Complex.continuous_re.comp (he j).continuous).continuousAt.tendsto.comp m.tendsto_loc
  refine ⟨fun m => easy_cash hr hn X (aims m),
    fun b z => cash s P X n (fun _ => e z) b, ?_, fun m => .of_forall (fun b => rfl)⟩
  intro b i j
  apply Differentiable.diffContOnCl
  simp only [cash, sweep, graphMat, overX_mul_apply]
  simp only [overX, kroneckerMap_apply, dial, diagonal_mul, mul_diagonal, Pi.neg_apply]
  fun_prop

variable [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange]

lemma subm_cash (h : MeromorphicJets.Current s P) (hn : Span W.thermalScale n M)
    (a : J → Cell W X) {e : ℂ → J → ℂ} (he : ∀ j, Differentiable ℂ (fun z => e z j)) :
    Subm (fun m : Menu W.U =>
      tally s (widen P (fun j => (e m.loc j).re)) n M a) := by
  have hs := (Bright.const (sheet n a)).subm_leak (.const (sheet n a)) (gleam_cash h hn X he)
  unfold tally
  have hm := hn.pos
  refine (hs.congr (w := fun m => leak (sheet n a) (sheet n a)
    (graphMat s (widen P (fun j => (e m.loc j).re)) X n)) ?_).mul (by positivity)
  intro m
  exact leak_cash_eq h hn a (tendsto_pi_nhds.mpr fun j =>
    (Complex.continuous_re.comp (he j).continuous).continuousAt.tendsto.comp m.tendsto_loc)

lemma psh_cash (h : MeromorphicJets.Current s P) (hn : Span W.thermalScale n M)
    (a : J → Cell W X) {e : ℂ → J → ℂ} (he : ∀ j, Differentiable ℂ (fun z => e z j)) :
    OAI.Analysis.Harmonic.Subharmonic (fun z => tally s (widen P (fun j => (e z j).re)) n M a) Set.univ := by
  have c := (continuous_widen h hn a).comp
    (continuous_pi fun j => Complex.continuous_re.comp (he j).continuous)
  refine ⟨c.continuousOn, fun z _ => Eventually.of_forall fun r => ?_⟩
  have sm := subm_cash h hn a (e := fun w => e (z + r * w)) (fun j => (he j).comp (by fun_prop))
  rw [OAI.Analysis.Harmonic.avg_eq_integral]
  simpa only [Menu.loc, plate_mid, mul_zero, add_zero, Function.comp_apply] using
    sm.le_integral (c.comp (show Continuous (fun w : Circle => z + r * (w : ℂ)) by fun_prop))
      (fun _ => le_rfl)

lemma box_tally (h : MeromorphicJets.Current s P) (hn : Span W.thermalScale n M)
    (a : J → Cell W X) (b c : J → ℝ) (t : I) :
    tally s (widen P ((1 - (t : ℝ)) • b + (t : ℝ) • c)) n M a ≤
      (1 - (t : ℝ)) * tally s (widen P b) n M a +
        (t : ℝ) * tally s (widen P c) n M a := by
  have g := psh_cash h hn a (e := fun z j => (1 - z) * b j + z * c j) (by intro; fun_prop)
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at g
  change OAI.Analysis.Harmonic.Subharmonic (fun z => tally s (widen P ((1 - z.re) • b + z.re • c)) n M a) _ at g
  simpa using (g.convex_real (fun _ => rfl)).2 (Set.mem_univ 0) (Set.mem_univ 1)
    (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel ..)

variable [Window.Supports] {loc : Y → Cell W X}

lemma average_tally (hr : Decay s P r) (hn : Span W.thermalScale n M)
    (h : Venue loc D) (a : J → C(Circle, Y)) :
    tally s P n M (fun i => loc (wCenter (a i))) ≤
      ∫ z, tally s P n M (fun i => loc (a i z)) ∂OAI.Analysis.Harmonic.circleMeasure := by
  have H : Bright (fun m => sheet n (fun i => loc (plate (wCenter (a i)) (a i) m))) :=
    bright_film _ (fun i => h.bright (a i)) (fun _ => ⟨_, fun _ => (h.strip _).lower⟩)
  have hm := hn.pos
  have g : Subm (fun m => tally s P n M (fun i => loc (plate (wCenter (a i)) (a i) m))) :=
    (H.subm_leak H (.const (hr.easy X n))).mul (by positivity)
  exact g.le_integral ((hr.tally_continuous hn).comp
    (continuous_pi fun i => h.isometry.continuous.comp (a i).continuous)) (fun _ => le_rfl)

end

/-! ## Stabilized cost -/

section
variable [Fintype J] [DecidableEq J] [Nonempty J] [Sound] [HasCellAction]

/-- Stabilized cost (on data of finite strip width). -/
def pool (s : MeromorphicJets.Seed S J) (P : J → Port S) (a : J → Cell W X) : ℝ :=
  limUnder atTop fun M => tally s P (depth W.thermalScale M) M a

variable [HasInterchange]

lemma Decay.pool_eq (h : Decay s P r) (hn : Span W.thermalScale n M)
    {a : J → Cell W X} (ha : ∀ i, Strip (a i) (cellO W X) D)
    (hm : 2 * D ≤ r * M) :
    pool s P a = tally s P n M a := by
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [eventually_ge_atTop M] with L hL
  exact h.tally_eq hn (span_depth _ (hn.pos.trans_le hL)) hm
    (hm.trans (mul_le_mul_of_nonneg_left hL h.pos.le)) ha

lemma pool_eventually (hc : MeromorphicJets.Current s P)
    (X : ThermalReg W.thermalScale) (D : ℝ) :
    ∀ᶠ M in atTop, 0 < M ∧ ∀ (a : J → Cell W X), (∀ i, Strip (a i) (cellO W X) D) →
      pool s P a = tally s P (depth W.thermalScale M) M a := by
  obtain ⟨r,h⟩ := current_decay hc
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * D / r)] with M hM e
  exact ⟨hM, fun a ha => h.pool_eq (span_depth _ hM) ha ((div_le_iff₀' h.pos).mp e)⟩

end

/-- Some exponent holds throughout a level downset. -/
lemma decay_down [Fintype J] [DecidableEq J] (h : MeromorphicJets.Current s P) :
    ∃ r > 0, ∀ e : J → ℝ, (∀ i, e i ≤ r) → Decay s (widen P e) r := by
  obtain ⟨a,ha,C,hC,k⟩ := h.decay
  refine ⟨a / 2, half_pos ha, fun e he => decay_of_add (half_pos ha) hC (fun i j m l => ?_)⟩
  unfold widen
  rw [h.scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  refine (mul_le_mul_of_nonneg_right (k i j m l) (Real.exp_nonneg _)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  linarith [mul_le_mul_of_nonneg_right (he i) (show 0 ≤ (m : ℝ) by positivity),
    mul_le_mul_of_nonneg_right (he j) (show 0 ≤ (l : ℝ) + 1 by positivity)]

lemma seed_margin [Fintype J] [DecidableEq J] [IsSurface S]
    (hp : Legal P) (hc : MeromorphicJets.Current s P) :
    ∃ d > 0, Legal (puff P d) ∧ ∀ e : J → ℝ, (∀ i, e i < d) →
      Legal (widen P e) ∧ s.Good (widen P e) := by
  obtain ⟨a,ha,p⟩ := hp.buffer
  obtain ⟨b,hb,k⟩ := hc.margin
  refine ⟨min a b, lt_min ha hb, p.puff_mono (min_le_left ..), fun e he =>
    ⟨p.puff_widen (fun i => (he i).le.trans (min_le_left ..)), k.acyclic,
      fun i x hx => k.frame i x ?_⟩⟩
  exact (P i).disk_mono ((he i).le.trans (min_le_right ..)) hx

/-! ## Runoff -/

/-- Target quantity for secant estimates; cf. `Seed.secant`. -/
def depthBill [Fintype J] (P : J → Port S) (f : S → Y) (a c : J → Y)
    (e : J → ℝ) (t h : ℝ) : ℝ :=
  Real.pi * ∑ i, ∫ z : Circle,
    let x := f ((P i).read t z)
    dist x (c i) ^ 2 / (t - h * e i) - dist x (a i) ^ 2 / t
    ∂OAI.Analysis.Harmonic.circleMeasure

/-- Proof subgoal: a single secant inequality. -/
def EnergyVariationBound : Prop :=
  ∀ [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] [Window.Supports]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {s : MeromorphicJets.Seed S J} {P : J → Port S}, Legal P → s.Good P →
  ∀ {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y] [DiskSpace Y] [CompleteSpace Y] [Nonempty Y]
    {loc : Y → Cell W X} {D : ℝ}, Venue loc D →
  ∀ (a b : J → Y) (e : J → ℝ), (∀ i, |e i| ≤ 1) →
  ∀ {f : S → Y}, Filled P a f →
    ∃ K : ℝ, ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      let h := τ * t
      let c := slide a b h
      pool s (widen P (h • e)) (loc ∘ c) - pool s P (loc ∘ a) ≤
        depthBill P f a c e t h + K * (h ^ 2 / t)

def Views : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {s : MeromorphicJets.Seed S J} {P : J → Port S}, Legal P → s.Good P →
  ∀ {t : MeromorphicJets.Scope S}, t.Ready s P → ∀ R : ℝ, View.{u} s P t R

variable [MeromorphicJets.Streams] [PureSpaceCriterion.{u}]

section
variable [IsSurface S] [CompactSpace S]
  [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] [Window.Supports]
  [Space Y] [DiskSpace Y] [CompleteSpace Y] {loc : Y → Cell W X}

private lemma grow [Fintype J] [DecidableEq J] [Nonempty J] [Nonempty Y]
    (g : EnergyVariationBound.{u}) (hp : Legal P) (hs : s.Good P) (hl : Venue loc D) :
    (∀ a, fee P a = pool s P (loc ∘ a)) ∧ Rates P (fee (X := Y)) := by
  have hc := MeromorphicJets.Streams.current hp hs
  obtain ⟨d,hd,k,m⟩ := seed_margin hp hc
  suffices h : Seed P d (fun e a => pool s (widen P e) (loc ∘ a)) by
    obtain ⟨e,r,_⟩ := PureSpaceCriterion.seed h
    rw [widen_zero] at e
    exact ⟨congrFun e.symm, r⟩
  have cur (r) (hr : ∀ i, r i < d) := MeromorphicJets.Streams.current (m r hr).1 (m r hr).2
  have dec (r) (hr : ∀ i, r i < d) := (current_decay (cur r hr)).choose_spec
  have eq (r) (hr : ∀ i, r i < d) :
      ∀ᶠ M in atTop, 0 < M ∧ ∀ (a : J → Y), pool s (widen P r) (loc ∘ a) =
        tally s (widen P r) (depth W.thermalScale M) M (loc ∘ a) := by
    filter_upwards [pool_eventually (cur r hr) X D] with M h
    exact ⟨h.1, fun a => h.2 _ (fun i => hl.strip _)⟩
  refine ⟨hd,k,?_,?_,?_,?_,?_⟩
  · intro r hr x
    obtain ⟨M,_,e⟩ := (eq r hr).exists
    rw [e]
    exact (dec r hr).tally_const ..
  · intro r hr
    obtain ⟨M,hM,e⟩ := (eq r hr).exists
    simp only [e]
    exact ((dec r hr).tally_continuous (span_depth _ hM)).comp
      (continuous_pi fun i => hl.isometry.continuous.comp (continuous_apply i))
  · intro r hr a
    obtain ⟨M,hM,e⟩ := (eq r hr).exists
    simp only [e]
    exact average_tally (dec r hr) (span_depth _ hM) hl _
  · intro a b c hb hc' t
    have ht (i) : ((1 - (t : ℝ)) • b + (t : ℝ) • c) i < d :=
      convex_Iio d (hb i) (hc' i) (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel ..)
    obtain ⟨M,⟨hM,et⟩,⟨_,eb⟩,_,ec⟩ := ((eq _ ht).and ((eq b hb).and (eq c hc'))).exists
    rw [et, eb, ec]
    exact box_tally hc (span_depth _ hM) (loc ∘ a) b c t
  · intro r hr a b e he f hf
    simpa only [widen_widen, depthBill, tsum_fintype] using
      g (m r hr).1 (m r hr).2 hl a b e he hf

private lemma pure_grown (g : EnergyVariationBound.{u}) (hl : Venue loc D) : PureSpace Y := by
  constructor
  intro _ S _ _ _ _ J _ P hp
  rcases isEmpty_or_nonempty J with _ | _
  · obtain ⟨d,hd,k⟩ := hp.buffer
    have t : Seed (X := Y) P d (fun _ _ => 0) := by
      refine ⟨hd,k,by simp,fun _ => continuous_const,by simp,by simp,?_⟩
      intro _ _ _ _ _ _ _ _
      exact ⟨0, .of_forall fun _ => .of_forall fun _ => by simp⟩
    exact (PureSpaceCriterion.seed t).2.1
  classical
  let := Fintype.ofFinite J
  obtain ⟨_,h⟩ := MeromorphicJets.Streams.exists_good hp
  exact (grow g hp h hl).2

end

theorem runoff [HasInterchange] (v : Views.{u}) (g : EnergyVariationBound.{u}) : Sail.{u} := by
  refine ⟨?_, ?_⟩
  · intro S _ _ _ _ J _ _ _ s P hp hs
    have hc := MeromorphicJets.Streams.current hp hs
    have d := current_decay hc
    refine ⟨d, d.choose_spec.norm, ?_, ?_, ?_, ?_⟩
    · intro t ht ι w X n p b i j x hx
      simp only [jetMat, overX, kroneckerMap_apply, Matrix.one_apply]
      split
      · simp only [one_mul]
        exact hc.hol_jets ht _ _ _ hx _ _
      · simp only [zero_mul]
        exact contMDiffAt_const
    · intro _ _ _ _ X _ _ hn
      exact records_of_current hc X hn
    · exact fun ht => v hp hs ht
    · intro _ _ _ _ _ _ _ _ Y _ _ _ _ _ _ _ hl _ _ _ _ hr hn hm a ha
      let : Nonempty Y := ⟨a (Classical.arbitrary J)⟩
      exact ((grow g hp hs hl).1 a).trans (hr.pool_eq hn ha hm)
  · intros
    exact pure_grown g (by assumption)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths
