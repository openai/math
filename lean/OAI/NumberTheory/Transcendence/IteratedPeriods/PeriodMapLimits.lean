module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.UniformPeriodEstimates
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskGaugeLimits
import OAI.NumberTheory.Transcendence.Geo.Analytic.Montel
import Mathlib.Analysis.Complex.LocallyUniformLimit
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.VExtension
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.VMonodromy
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.ROrbit
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart

/-!
# Limits of polarized period maps

A pointwise gauge limit of positive horizontal flags remains horizontal
where the limit is positive. The uniform height estimate supplies
positivity near the cusp, so the limiting flags vary horizontally and
have normalized holomorphic gauges on the unipotent power covers.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

open Matrix Filter Metric MumfordTate.Spec Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS (Horizontal)
open MumfordTate.Spec.Pairing
open scoped Topology Matrix.Norms.Operator

variable {n : Type} [DecidableEq n] [Fintype n]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {α : Type} {x : E}

section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {g : α → E → V} {f : E → V} {s : Set E}

omit [FiniteDimensional ℂ E] in
lemma tendsto_fderiv_of_locallyUniformlyOn {l : Filter α}
    (hs : IsOpen s) (hx : x ∈ s)
    (tg : TendstoLocallyUniformlyOn g f l s)
    (hg : ∀ᶠ t in l, DifferentiableOn ℂ (g t) s)
    (hf : DifferentiableAt ℂ f x)
    (d : E) :
    Tendsto (fun t => fderiv ℂ (g t) x d) l (𝓝 (fderiv ℂ f x d)) := by
  let p (z : ℂ) := x + z • d
  have ex : p 0 = x := by simp [p]
  have dp : Differentiable ℂ p := by unfold p; fun_prop
  have dp0 : HasDerivAt p d 0 := by
    simpa [p] using ((hasDerivAt_id' (0:ℂ)).smul_const d).const_add x
  have eq (v : E → V) (hv : DifferentiableAt ℂ v x) :
      deriv (v ∘ p) 0 = fderiv ℂ v x d := by
    exact (HasFDerivAt.comp_hasDerivAt _ (by rw [ex]; exact hv.hasFDerivAt) dp0).deriv
  have maps : Set.MapsTo p (p ⁻¹' s) s := fun _ => id
  rw [← eq f hf]
  apply (((tg.comp p maps dp.continuous.continuousOn).deriv
    (hg.mono fun _ h => h.comp dp.differentiableOn maps)
    (hs.preimage dp.continuous)).tendsto_at (show p 0 ∈ s by rwa [ex])).congr'
  exact hg.mono fun _ h => eq _ (h.differentiableAt (hs.mem_nhds hx))

lemma exists_holomorphic_gauge_limit {l : Ultrafilter α} {C : ℝ}
    (hs : IsOpen s) (hx : x ∈ s)
    (hg : ∀ᶠ t in l, ∀ y ∈ s, DifferentiableAt ℂ (g t) y ∧ ‖g t y‖ ≤ C) :
    ∃ f : E → V, AnalyticAt ℂ f x ∧
    (∀ y ∈ s, Tendsto (fun t => g t y) l (𝓝 (f y))) ∧
    ∀ d, Tendsto (fun t => fderiv ℂ (g t) x d) l (𝓝 (fderiv ℂ f x d)) := by
  let f y := limUnder l (fun t => g t y)
  have tg : TendstoLocallyUniformlyOn g f l s := by
    apply tendstoLocallyUniformlyOn_of_joint hs
    intro y hy
    apply tendsto_ultralim
    exact mem_prod_iff.mpr ⟨_, eventually_iff.mp hg, s, hs.mem_nhds hy, fun _ h => h.1 _ h.2⟩
  have dg : ∀ᶠ t in l, DifferentiableOn ℂ (g t) s :=
    hg.mono fun _ h y hy => (h y hy).1.differentiableWithinAt
  have an := analyticOnNhd_of_limit tg dg hs x hx
  exact ⟨f, an, fun _ => tg.tendsto_at, tendsto_fderiv_of_locallyUniformlyOn hs hx tg dg an.differentiableAt⟩

end

variable {B : Pairing n} {r : ℝ}
variable {f : E → Filtration n} {a : α → E → Filtration n} {l : Filter α}

omit [FiniteDimensional ℂ E] in
lemma exists_common_period_chart (hr : 0 < r)
    (hp : B.Positive (f x))
    (ha : ∀ᶠ t in l, ∀ y ∈ ball x r, B.Positive (a t y) ∧ Horizontal (a t) y)
    (cr : ConvergesByGauges l (fun t => a t x) (f x)) :
    ∃ s : Set E, IsOpen s ∧ x ∈ s ∧ s ⊆ ball x r ∧
      ∀ᶠ t in l, ∀ y ∈ s,
        hp.ChartAt (a t y) (ball 1 1) ∧ ∃ g, B.Gauge (f x) (a t y) g := by
  have near := hp.chartAt (ball_mem_nhds _ zero_lt_one)
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp
    (eventually_iff.mp ((continuous_mul.tendsto ((1 : Mat n),1)).eventually
      (by rw [one_mul]; exact near)))
  obtain ⟨δ,hδ,hδ',step⟩ := exists_nearby_gauge hp hV
  refine ⟨_, isOpen_ball, mem_ball_self (mul_pos hδ hr),
    ball_subset_ball (mul_lt_of_lt_one_left hr hδ').le, ?_⟩
  obtain ⟨g,tg,e⟩ := cr
  filter_upwards [ha,e,tg.eventually (hp.near_isom hU)] with t ht et h y hy
  obtain ⟨m,hm,iso,em⟩ := h
  obtain ⟨v,hv,b⟩ := step hr ht ⟨iso, em.trans et.symm⟩ y (mem_ball.mp hy).le
  exact ⟨b.push ▸ sub (a := (m,v)) ⟨hm,hv⟩, _, b⟩

lemma horizontal_of_ultrafilter_gauge_limit {l : Ultrafilter α} (hr : 0 < r)
    (hp : B.Positive (f x))
    (ha : ∀ᶠ t in l, ∀ y ∈ ball x r, B.Positive (a t y) ∧ Horizontal (a t) y)
    (cr : ∀ y ∈ ball x r, ConvergesByGauges l (fun t => a t y) (f y)) :
    Horizontal f x := by
  have cx := cr _ (mem_ball_self hr)
  obtain ⟨s,hs,hx,sub,chart⟩ := exists_common_period_chart hr hp ha cx
  constructor
  · intro p
    filter_upwards [hs.mem_nhds hx] with y hy
    obtain ⟨t,ht,eq⟩ := (chart.and (cr y (sub hy)).finrank_eventually).exists
    obtain ⟨g,hg⟩ := (ht y hy).2
    rw [← eq, ← hg.push, finrank_push hg.unit]
  intro p v hv
  let g t y := hp.lift (a t y) *ᵥ v
  have hg : ∀ᶠ t in l, ∀ y ∈ s, AnalyticAt ℂ (g t) y ∧
      ‖g t y‖ ≤ (1 + ‖(1 : Mat n)‖) * ‖v‖ ∧ g t y ∈ a t y p := by
    filter_upwards [chart,ha] with t c h y hy
    have z := (c y hy).1
    have fr := FramedAt.of_horizontal (h y (sub hy)).2
      ((hs.eventually_mem hy).mono fun u hu => (h u (sub hu)).1)
    refine ⟨((mvEval v).analyticAt _).comp (fr.lift z),
      (Matrix.linfty_opNorm_mulVec _ _).trans ?_, ?_⟩
    · gcongr
      exact (norm_le_norm_add_norm_sub _ _).trans (by
        rw [add_comm, norm_sub_rev, ← dist_eq_norm]
        exact add_le_add (mem_ball.mp z.mem).le le_rfl)
    · exact z.push ▸ mulVec_mem_push _ hv
  obtain ⟨w,aw,tw,dw⟩ := exists_holomorphic_gauge_limit hs hx
    (hg.mono fun t h y hy => ⟨(h y hy).1.differentiableAt, (h y hy).2.1⟩)
  refine ⟨w, ⟨aw, ?_⟩, ?_, ?_⟩
  · filter_upwards [hs.mem_nhds hx] with y hy
    exact (cr y (sub hy)).mem_of_tendsto (tw y hy) (hg.mono fun _ h => (h y hy).2.2)
  · apply tendsto_nhds_unique (tw x hx)
    obtain ⟨k,tk,e⟩ := cx
    have lim : Tendsto (fun t => hp.lift (a t x)) l (𝓝 1) :=
      (hp.tendsto_lift.comp tk).congr' (e.mono fun _ h => congrArg hp.lift h.symm)
    have tv : mvEval v 1 = v := one_mulVec _
    exact tv ▸ ((mvEval v).continuous.tendsto 1).comp lim
  · intro d
    apply cx.mem_of_tendsto (dw d)
    filter_upwards [hg,ha] with t h ht
    exact section_lowers hs hx
      (fun _ hy => (ht _ (sub hy)).1) (fun _ hy => (ht _ (sub hy)).2)
      ⟨(h x hx).1, (hs.eventually_mem hx).mono fun y hy => (h y hy).2.2⟩ d

/-- Pointwise limit of positive horizontal flags is horizontal
where positive. -/
public lemma horizontal_of_gauge_limit [l.NeBot] (hr : 0 < r)
    (hp : B.Positive (f x))
    (ha : ∀ᶠ t in l, ∀ y ∈ ball x r, B.Positive (a t y) ∧ Horizontal (a t) y)
    (cr : ∀ y ∈ ball x r, ConvergesByGauges l (fun t => a t y) (f y)) :
    Horizontal f x :=
  horizontal_of_ultrafilter_gauge_limit hr hp (ha.filter_mono (Ultrafilter.of_le l))
    (fun y hy => (cr y hy).comp (tendsto_id.mono_left (Ultrafilter.of_le l)))

end OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

open Matrix Filter MumfordTate.Spec
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS (Horizontal)
open MumfordTate.Spec.Pairing
open NormedSpace (exp)
open scoped Topology

open BoundaryDisk

local notation "high" => highIm

variable {n : Type} [DecidableEq n] [Fintype n]

@[expose] public def monodromyShift (N : Mat n) (a : ℂ) : Fil n → Fil n :=
  push (exp (a • N))

@[expose] public def HasUntwistedLimit (N : Mat n) (f : ℂ → Fil n) (F : Fil n) :=
  ConvergesByGauges high (fun z => monodromyShift N (-z) (f z)) F

@[expose] public def limitFlag (T : Mat n) (f : ℂ → Fil n) : Fil n :=
  Classical.epsilon (HasUntwistedLimit (logarithm T) f)

public lemma monodromyShift_add (N : Mat n) (a b : ℂ) (F : Fil n) :
    monodromyShift N (a+b) F = monodromyShift N a (monodromyShift N b F) := by
  rw [monodromyShift, add_smul, Matrix.exp_add_of_commute _ _
    (((Commute.refl _).smul_left _).smul_right _), push_mul]
  rfl

public lemma monodromyShift_zero (N : Mat n) (F : Fil n) :
    monodromyShift N 0 F = F := by simp [monodromyShift]

variable {B : Pairing n} {m : ℤ} {T N : Mat n} {r : ℝ} {d : ℕ}
  {f : ℂ → Fil n} {F : Fil n}

public lemma HasUntwistedLimit.shift (h : HasUntwistedLimit N f F) (a : ℂ) :
    ConvergesByGauges high (fun w => monodromyShift N (a-w) (f w)) (monodromyShift N a F) :=
  (ConvergesByGauges.map h (Matrix.isUnit_exp (a • N))).congr
    (.of_forall fun _ => (monodromyShift_add ..).symm)

namespace IsPolarizedPeriodDisk

local notation "Line" => Unit → ℂ

def translateLine (r : ℝ) (z : Line) := z () + r * Complex.I

lemma toTube (h : IsPolarizedPeriodDisk B m T r f) :
    B.Tube (fun _ => T) (f ∘ translateLine r) := by
  have ok z (hz : High 0 z) : r < (translateLine r z).im := by
    simpa [translateLine] using hz ()
  refine ⟨fun _ => h.isom, fun _ _ => Commute.refl _, fun _ hz => (h.pure _ (ok _ hz)).1,
    fun z hz => (h.horizontal _ (ok _ hz)).comp ?_, ?_⟩
  · exact ((ContinuousLinearMap.proj () : (Line) →L[ℂ] ℂ).analyticAt _).add analyticAt_const
  · rintro z hz ⟨⟩
    simpa [translateLine, add_right_comm (z ()) 1] using h.step _ (ok _ hz)

public lemma quasiUnipotent (h : IsPolarizedPeriodDisk B m T r f) : IsQuasiUnipotent T := by
  obtain ⟨d,hd,e⟩ := h.toTube.unipotent (fun _ => h.integral)
  exact ⟨d,hd,e ()⟩

def scaledLogarithm (T : Mat n) (d : ℕ) : Unit → Mat n :=
  fun _ => (d : ℂ) • logarithm T

def liftedPeriodMap (r : ℝ) (d : ℕ) (f : ℂ → Fil n) (z : Line) :=
  f (translateLine r ((d : ℂ) • z))

lemma exists_logarithmicTube (h : IsPolarizedPeriodDisk B m T r f) (hd : IsUnipotentCover T d) :
    ∃ G, B.LogTube (scaledLogarithm T d) (liftedPeriodMap r d f) G := by
  have tube : B.Tube (fun i => exp (scaledLogarithm T d i)) (liftedPeriodMap r d f) := by
    simp only [scaledLogarithm, hd.exp_logarithm]
    exact h.toTube.cover hd.pos
  obtain ⟨G,v⟩ := tube.variation
  refine ⟨G, ⟨fun _ => (logarithm_nil T).smul _, fun _ _ => Commute.refl _, fun _ => ?_⟩, tube, v⟩
  rw [scaledLogarithm, hd.smul_logarithm]
  exact skew_log (u := (h.isom.pow d).isUnit.unit) (h.isom.pow d) hd.2

public lemma isSkew_logarithm (h : IsPolarizedPeriodDisk B m T r f) : B.Skew (logarithm T) := by
  obtain ⟨d,hd⟩ := h.quasiUnipotent
  obtain ⟨_,k⟩ := h.exists_logarithmicTube hd
  have := (k.logs.skew ()).real (d : ℝ)⁻¹
  rwa [scaledLogarithm, Complex.ofReal_inv, Complex.ofReal_natCast, inv_smul_smul₀ hd.ne] at this

def inverseCoverLine (r : ℝ) (d : ℕ) (z : ℂ) : Line := fun _ => (z - r * Complex.I) / d

lemma inverseCoverLine_im (r : ℝ) (d : ℕ) (z : ℂ) (i) : (inverseCoverLine r d z i).im = (z.im-r)/d := by
  simp [inverseCoverLine]

lemma tendsto_inverseCoverLine (r : ℝ) (hd : IsUnipotentCover T d) :
    Tendsto (inverseCoverLine r d) high (deep Unit) := by
  rw [tendsto_deep_iff]
  simp only [inverseCoverLine_im]
  exact fun _ => (tendsto_atTop_add_const_right _ (-r) tendsto_comap).atTop_div_const
    (by exact_mod_cast hd.pos)

lemma liftedPeriodMap_inverseCoverLine (hd : IsUnipotentCover T d) (z : ℂ) : liftedPeriodMap r d f (inverseCoverLine r d z) = f z := by
  rw [liftedPeriodMap, translateLine, Pi.smul_apply, inverseCoverLine, smul_eq_mul, mul_div_cancel₀ _ hd.ne, sub_add_cancel]

lemma shift_scaledLogarithm (T : Mat n) (d : ℕ) (x : Line) :
    shift (scaledLogarithm T d) x = exp ((x () * (d : ℂ)) • logarithm T) := by
  simp [shift, pencil, scaledLogarithm, smul_smul]

def scaledParameter (r : ℝ) (d : ℕ) (q : ℂ) : Line :=
  fun _ => q * qCover d (-(r * Complex.I))

lemma qexp_inverseCoverLine (r : ℝ) (d : ℕ) (z : ℂ) :
    qexp (inverseCoverLine r d z) = scaledParameter r d (qCover d z) := by
  funext i
  simp only [qexp_apply, inverseCoverLine, scaledParameter, qCover, Function.Periodic.qParam, ← Complex.exp_add]
  push_cast
  congr 1
  ring

open scoped Matrix.Norms.Elementwise in
omit [DecidableEq n] in
lemma analyticAt_matrix_of_eventually_differentiableAt {v : ℂ → Mat n}
    (h : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ v z) : AnalyticAt ℂ v 0 :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr h

open scoped Matrix.Norms.Operator in
public lemma extend_limitFlag (h : IsPolarizedPeriodDisk B m T r f) (hd : IsUnipotentCover T d) :
    Lowers (logarithm T) (limitFlag T f) ∧
    HasLimitHodgeFiltration (logarithm T) (fun _ => ⊤) f d (limitFlag T f) := by
  obtain ⟨G,k⟩ := h.exists_logarithmicTube hd
  obtain ⟨u,e⟩ := k.exists_ext
  let v (q : ℂ) := exp ((-(r*Complex.I)) • logarithm T) * u (scaledParameter r d q)
  have z : scaledParameter r d 0 = 0 := by funext; exact zero_mul _
  have unit : IsUnit (v 0) := (Matrix.isUnit_exp _).mul (z.symm ▸ e.unit)
  have ext : HasLimitHodgeFiltration (logarithm T) (fun _ => ⊤) f d (push (v 0) G) := by
    refine ⟨fun q => v q * (v 0)⁻¹, ?_, mat_mul_inv unit, .of_forall fun _ _ => le_top, ?_⟩
    · have a : AnalyticAt ℂ (scaledParameter r d) 0 :=
        AnalyticAt.pi (f := fun _ q => q * _) (fun _ => analyticAt_id.mul analyticAt_const)
      have b : AnalyticAt ℂ u (scaledParameter r d 0) := by rw [z]; exact e.hol
      have ag : AnalyticAt ℂ (fun q => v q * (v 0)⁻¹) 0 :=
        (analyticAt_const.mul (b.comp a)).mul analyticAt_const
      -- The gauge statement uses an entrywise matrix norm.
      rw [Complex.analyticAt_iff_eventually_differentiableAt] at ag
      exact analyticAt_matrix_of_eventually_differentiableAt ag
    · filter_upwards [(tendsto_inverseCoverLine r hd).eventually e.period] with w hw
      rw [liftedPeriodMap_inverseCoverLine hd, qexp_inverseCoverLine, shift_scaledLogarithm, inverseCoverLine, div_mul_cancel₀ _ hd.ne] at hw
      change f w = monodromyShift _ (_ - _) _ at hw
      rw [sub_eq_add_neg, monodromyShift_add] at hw
      intro p
      change f w p = push _ (push (v 0) G) p
      rw [push_mul, ← push_mul _ (v 0), mul_assoc, mat_inv_mul unit, mul_one, hw]
      exact congrArg (fun F => monodromyShift (logarithm T) w F p) (push_mul _ _ _).symm
  have cr : HasUntwistedLimit (logarithm T) f (limitFlag T f) :=
    Classical.epsilon_spec ⟨_, ext.convergesByGauges hd.pos⟩
  rw [ConvergesByGauges.unique cr (ext.convergesByGauges hd.pos)]
  refine ⟨?_, ext⟩
  unfold v
  rw [z, push_mul]
  refine Lowers.push_of_commute ?_ ((Commute.refl _).smul_right _).exp_right
  intro p x hx
  have low := e.lowers.self_of_nhds () rfl p x hx
  rwa [scaledLogarithm, smul_mulVec, Submodule.smul_mem_iff _ hd.ne] at low

public lemma hasUntwistedLimit (h : IsPolarizedPeriodDisk B m T r f) :
    HasUntwistedLimit (logarithm T) f (limitFlag T f) :=
  let ⟨_,hd⟩ := h.quasiUnipotent
  (h.extend_limitFlag hd).2.convergesByGauges hd.pos

end IsPolarizedPeriodDisk

open IsPolarizedPeriodDisk

/-- Uniform height increment for shifted positivity. -/
@[expose] public def UniformPeriodBound (B : Pairing n) (m : ℤ) (T : Mat n) (C : ℝ) : Prop :=
  ∀ {r f}, IsPolarizedPeriodDisk B m T r f →
    ∀ z : ℂ, r + C < z.im →
      ∀ {α : Type} {l : Filter α} [l.NeBot] (w : α → ℂ) (G : Fil n),
        (∀ᶠ t in l, z.im ≤ (w t).im) →
        ConvergesByGauges l (fun t => monodromyShift (logarithm T) (z-w t) (f (w t))) G →
        B.Positive G ∧ ∀ x, B.lengthSq G x ≤ 2 * B.lengthSq (f z) x

public lemma exists_uniformPeriodBound (B : Pairing n) (m : ℤ) (q : IsQuasiUnipotent T) : ∃ C, UniformPeriodBound B m T C := by
  obtain ⟨c,h⟩ := laterPeriodsBound_eventually B
  obtain ⟨d,hd⟩ := q
  have dp : (0:ℝ) < d := by exact_mod_cast hd.pos
  refine ⟨c*d, ?_⟩
  intro r f v z hz α l ne w G hi cr
  have hb : High c (inverseCoverLine r d z) := by
    intro i
    rw [inverseCoverLine_im, lt_div_iff₀ dp, lt_sub_iff_add_lt']
    exact hz
  obtain ⟨_,k⟩ := v.exists_logarithmicTube hd
  rw [← liftedPeriodMap_inverseCoverLine (f := f) (r := r) hd z]
  apply h _ hb k.logs k.tube (l := l) (fun t => inverseCoverLine r d (w t))
  · filter_upwards [hi] with t ht
    rw [inverseCoverLine_im, inverseCoverLine_im]; gcongr
  · apply cr.congr
    refine .of_forall fun _ => ?_
    dsimp only
    rw [liftedPeriodMap_inverseCoverLine hd, shift_scaledLogarithm, Pi.sub_apply, inverseCoverLine, inverseCoverLine, ← sub_div,
      div_mul_cancel₀ _ hd.ne, sub_sub_sub_cancel_right]
    rfl

namespace UniformPeriodBound

variable {C : ℝ}

public lemma orbit_bounds (c : UniformPeriodBound B m T C) (h : IsPolarizedPeriodDisk B m T r f)
    (z : ℂ) (hz : r+C < z.im) :
    B.Positive (monodromyShift (logarithm T) z (limitFlag T f)) ∧
    ∀ x, B.lengthSq (monodromyShift (logarithm T) z (limitFlag T f)) x ≤ 2 * B.lengthSq (f z) x :=
  c h z hz (l := highIm) _ _ (tendsto_comap.eventually (eventually_ge_atTop _))
    (h.hasUntwistedLimit.shift z)

public lemma shifted_positive (c : UniformPeriodBound B m T C) (h : IsPolarizedPeriodDisk B m T r f)
    (z : ℂ) (hz : r+C < z.im) (w : ℂ) (hw : z.im ≤ w.im) :
    B.Positive (monodromyShift (logarithm T) (z-w) (f w)) :=
  (c h z hz (l := high) (fun _ => w) _ (.of_forall fun _ => hw)
    ⟨_, tendsto_const_nhds, .of_forall fun _ => (push_one _).symm⟩).1

public lemma horizontal_limitFlag {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X]
    (c : UniformPeriodBound B m T C)
    {f : X → ℂ → Fil n} {x : X}
    (h : ∀ᶠ y in 𝓝 x, IsPolarizedPeriodDisk B m T r (f y) ∧ ∀ z : ℂ, r < z.im → Horizontal (f · z) y) :
    Horizontal (fun y => limitFlag T (f y)) x := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, r+C < z.im := ⟨⟨0,_⟩, lt_add_one _⟩
  obtain ⟨_,hd,ok⟩ := Metric.mem_nhds_iff.mp (eventually_iff.mp h)
  have hh : Horizontal (fun y => monodromyShift (logarithm T) z (limitFlag T (f y))) x := by
    refine horizontal_of_gauge_limit hd (c.orbit_bounds h.self_of_nhds.1 z hz).1 ?_
      (fun y hy => (ok hy).1.hasUntwistedLimit.shift z)
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (max r z.im))]
      with w hw y hy
    obtain ⟨lt1,lt2⟩ := max_lt_iff.mp hw
    exact ⟨c.shifted_positive (ok hy).1 _ hz _ lt2.le,
      horizontal_push ((ok hy).2 w lt1) (Matrix.isUnit_exp _)⟩
  exact (horizontal_push hh (Matrix.isUnit_exp (-z • logarithm T))).congr
    (.of_forall fun _ => by dsimp only; rw [← monodromyShift, ← monodromyShift_add, neg_add_cancel, monodromyShift_zero])

end UniformPeriodBound

end OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
