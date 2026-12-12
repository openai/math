module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatSquaredDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Radial smoothing kernel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

variable {k : Kind}

lemma Face.pres [Keel] (m : Face k) (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) :
    MeasurePreserving a m.g.area m.g.area := by
  refine ⟨a.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply a.continuous.measurable hs,
    ←(Keel.isom_pull m.fits ha a.isometry).area_image ha
      a.toHomeomorph.isLocalHomeomorph (hs.preimage a.continuous.measurable)
        a.injective.injOn, image_preimage_eq _ a.surjective]

lemma gauge_cont : Continuous (Function.uncurry (gauge (k := k))) := by
  change Continuous (fun p : k.Plane × k.Plane => gauge p.1 p.2)
  cases k <;> simp only [gauge,dial] <;> fun_prop

structure RadialKernel (m : Face k) where
  radius : ℝ
  pos : 0 < radius
  shape : ℝ → ℝ
  smooth : ContDiff ℝ 2 shape
  high : ℝ
  sign : ∀ z, 0 ≤ shape z
  bound : ∀ z, shape z ≤ high
  drop : ∀ x y : k.Plane, radius ≤ dist x y → shape (gauge x y) = 0
  mass : ∀ x, (∫ y, shape (gauge x y) ∂m.g.area) = 1

lemma puff [Keel] [QuotientMetricLaws] (m : Face k) {r} (hr : 0 < r) :
    ∃ p : RadialKernel m, p.radius = r := by
  have := Keel.proper k
  have : Nonempty k.Plane := by cases k <;> unfold Kind.Plane <;> infer_instance
  obtain ⟨o⟩ := this
  let f : ContDiffBump (0 : ℝ) :=
    ⟨dial k r / 2,dial k r,half_pos (dial_pos _ hr),half_lt_self (dial_pos _ hr)⟩
  let c := ∫ y, f (gauge o y) ∂m.g.area
  have drop (x y : k.Plane) (h : r ≤ dist x y) : f (gauge x y) = 0 := by
    apply f.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gauge_nonneg ..)]
    exact (radialScale_strict k).monotoneOn hr.le dist_nonneg h
  have cp : 0 < c := by
    have t : Continuous (fun y => f (gauge o y)) :=
      f.continuous.comp (gauge_cont.comp (continuous_const.prodMk continuous_id))
    refine integral_pos_of_integrable_nonneg_nonzero (x := o) t
      (t.integrable_of_hasCompactSupport ?_) (fun _ => f.nonneg) (by simp [f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le)])
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o r)
    exact fun y hy => le_of_not_gt (fun h => hy (drop o y ((dist_comm y o) ▸ h.le)))
  refine ⟨⟨r, hr, fun z => f z / c, f.contDiff.div_const _, 1 / c,
    fun z => div_nonneg f.nonneg cp.le,
    fun z => div_le_div_of_nonneg_right f.le_one cp.le,
    fun x y h => by rw [drop x y h, zero_div], fun x => ?_⟩, rfl⟩
  obtain ⟨_,_,move⟩ := QuotientMetricLaws.move
  obtain ⟨a,ha,surj,isom,e,-⟩ := move o x
  let b : k.Plane ≃ᵢ k.Plane := ⟨Equiv.ofBijective a ⟨isom.injective,surj⟩,isom⟩
  have t (y) : gauge x (b y) = gauge o y :=
    congrArg (dial k) (e ▸ isom.dist_eq o y)
  rw [integral_div, ←(m.pres b ha).integral_comp b.toHomeomorph.measurableEmbedding]
  simp_rw [t]
  exact div_self cp.ne'

namespace RadialKernel
variable {m : Face k} (p : RadialKernel m) {x y : k.Plane}

def ker (x y : k.Plane) := p.shape (gauge x y)
def avg (f : k.Plane → ℝ) (x) := ∫ y, f y * p.ker x y ∂m.g.area

lemma high_nn : 0 ≤ p.high := (p.sign 0).trans (p.bound 0)

lemma sym (x y) : p.ker x y = p.ker y x := congrArg _ (gauge_comm ..)

lemma cont : Continuous (Function.uncurry p.ker) :=
  p.smooth.continuous.comp gauge_cont

lemma cont_right (x) : Continuous (p.ker x) :=
  p.cont.comp (continuous_const.prodMk continuous_id)

lemma off (hy : y ∉ closedBall x p.radius) : p.ker x y = 0 :=
  p.drop _ _ (by rw [dist_comm]; exact (lt_of_not_ge hy).le)

lemma lap_sym [Keel] (x y : k.Plane) :
    m.lap (p.ker x) y = m.lap (fun t => p.ker t y) x := by
  rw [show (fun t => p.ker t y) = p.ker y from funext (fun _ => p.sym ..)]
  unfold ker
  change m.lap (p.shape ∘ gauge x) y = m.lap (p.shape ∘ gauge y) x
  rw [(Face.lap_comp (m.nice_gauge x y) p.smooth.contDiffAt).2,
    (Face.lap_comp (m.nice_gauge y x) p.smooth.contDiffAt).2,
    (m.jets x y).1,(m.jets x y).2,(m.jets y x).1,(m.jets y x).2,gauge_comm x y]

lemma both {z w} (hz : z ∈ m.c.source) (hw : w ∈ m.c.source) :
    ContDiffAt ℝ 2 (fun t : ℂ × ℂ => p.ker (m.c t.1) (m.c t.2)) (z,w) :=
  p.smooth.contDiffAt.comp _ (Dial.both m hz hw)

lemma avg_on {s} (hs : closedBall x p.radius ⊆ s) (f : k.Plane → ℝ) :
    p.avg f x = ∫ y in s, f y * p.ker x y ∂m.g.area :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ h => by rw [p.off (fun hy => h (hs hy)), mul_zero])).symm

lemma avg_const (a : ℝ) (x) : p.avg (fun _ => a) x = a := by
  unfold avg ker
  rw [integral_const_mul, p.mass, mul_one]

variable [Keel]
lemma int {f : k.Plane → ℝ} (hf : IntegrableOn f (closedBall x p.radius) m.g.area) :
    IntegrableOn (fun y => f y * p.ker x y) (closedBall x p.radius) m.g.area :=
  letI := Keel.proper k
  hf.mul_continuousOn (p.cont_right x).continuousOn (isCompact_closedBall ..)

def wind (x : k.Plane) (f : k.Plane → ℝ) :=
  IntegrableOn f (closedBall x p.radius) m.g.area

lemma wind_const (x) (a) : p.wind x (fun _ => a) :=
  letI := Keel.proper k
  continuousOn_const.integrableOn_compact (isCompact_closedBall ..)

lemma avg_mono {f g} (hf : p.wind x f) (hg : p.wind x g)
    (h : ∀ᵐ y ∂m.g.area, y ∈ closedBall x p.radius → f y ≤ g y) :
    p.avg f x ≤ p.avg g x := by
  rw [p.avg_on .rfl f,p.avg_on .rfl g]
  apply integral_mono_ae (p.int hf) (p.int hg)
  rw [EventuallyLE, ae_restrict_iff' measurableSet_closedBall]
  exact h.mono fun y h hy => mul_le_mul_of_nonneg_right (h hy) (p.sign _)

lemma avg_bound {f} {a} (hf : p.wind x f)
    (h : ∀ᵐ y ∂m.g.area, y ∈ closedBall x p.radius → f y ≤ a) :
    p.avg f x ≤ a :=
  (p.avg_mono hf (p.wind_const x a) h).trans_eq (p.avg_const a x)

lemma avg_lower {f} {a} (hf : p.wind x f)
    (h : ∀ᵐ y ∂m.g.area, y ∈ closedBall x p.radius → a ≤ f y) :
    a ≤ p.avg f x :=
  (p.avg_const a x).ge.trans (p.avg_mono (p.wind_const x a) hf h)

lemma avg_add {f g} (hf : p.wind x f) (hg : p.wind x g) :
    p.avg (f + g) x = p.avg f x + p.avg g x := by
  rw [p.avg_on .rfl (f + g),p.avg_on .rfl f,p.avg_on .rfl g,
    ←integral_add (p.int hf) (p.int hg)]
  simp only [Pi.add_apply, add_mul]

omit [Keel] in
lemma avg_mul (a : ℝ) (f : k.Plane → ℝ) (x) :
    p.avg (fun y => a * f y) x = a * p.avg f x := by
  unfold avg
  simp_rw [mul_assoc, integral_const_mul]

lemma avg_comp (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) (f : k.Plane → ℝ) (x) :
    p.avg (f ∘ a) x = p.avg f (a x) := by
  unfold avg
  conv_rhs => rw [← (m.pres a ha).integral_comp a.toHomeomorph.measurableEmbedding]
  simp only [ker,gauge,Function.comp_apply,a.dist_eq]

end RadialKernel
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
