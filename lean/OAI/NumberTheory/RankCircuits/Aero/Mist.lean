module

public import OAI.NumberTheory.RankCircuits.Aero.Beam

/-! # Exponential tilt estimates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Warm
open MeasureTheory
variable {a D : ℝ} {f : ℝ → ℝ}

/-- Thickness at a point, as a function of tilt. -/
def mist (a : ℝ) (f : ℝ → ℝ) (x t : ℝ) :=
  a * Real.exp (-a*x + t*f x)

def mean (a : ℝ) (f : ℝ → ℝ) (D : ℝ) :=
  ∫ x in Set.Ioi (0:ℝ), mist a f x D⁻¹

/-- Charge in excess of nominal. -/
def shift (a : ℝ) (f : ℝ → ℝ) (D : ℝ) :=
  D * (mean a f D - 1)

def MistOK (a : ℝ) (f : ℝ → ℝ) (D : ℝ) :=
  0 < a ∧ 0 < D ∧ ContinuousOn f (Set.Ici 0) ∧
  IntegrableOn (fun x => mist a f x D⁻¹) (Set.Ioi (0:ℝ))

lemma mist_zero (ha : 0 < a) :
    (∫ x in Set.Ioi (0:ℝ), mist a f x 0) = 1 := by
  simp [-neg_mul,mist, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha),ha.ne']

lemma mistOK_zero (ha : 0 < a) (hD : 0 < D) :
    MistOK a 0 D :=
  ⟨ha,hD,continuousOn_const,by
    simpa [mist] using! (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul a⟩

lemma shift_zero (ha : 0 < a) :
    shift a 0 D = 0 := by
  simp [shift, mean, show ∀ x, mist a 0 x D⁻¹ = mist a 0 x 0 by simp [mist], mist_zero ha]

lemma convex_mist (ha : 0 < a) (x : ℝ) :
    ConvexOn ℝ Set.univ (mist a f x) :=
  ConvexOn.smul ha.le (convexOn_exp.comp_affineMap
    (AffineMap.const ℝ ℝ (-a*x) + (LinearMap.toSpanSingleton ℝ ℝ (f x)).toAffineMap))


lemma mist_zone (ha : 0 < a) (hf : Gauge f) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r →
      IntegrableOn (fun x => mist a f x t) (Set.Ioi (0:ℝ)) := by
  obtain ⟨hf,C,hC⟩ := hf
  have h := (continuous_id'.tendsto (0:ℝ)).mul_const C
  rw [zero_mul] at h
  obtain ⟨r,hr,g⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (h.mono_left nhdsWithin_le_nhds |>.eventually_lt_const ha)).exists
  change 0 < r at hr
  refine ⟨r,hr,fun t ht => ?_⟩
  refine ((integrableOn_exp_mul_Ioi (sub_neg.mpr g) 0).const_mul
    (a * Real.exp (r*C))).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have := hf.mono Set.Ioi_subset_Ici_self
    unfold mist; fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mist,Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ ha.le
    have b : t*f x ≤ r*(C*(1+x)) := (le_abs_self (t*f x)).trans (by rw [abs_mul]; exact mul_le_mul ht (hC x hx.le) (abs_nonneg _) hr.le)
    exact Real.exp_le_exp.mpr (by linarith)

lemma mist_eventually (ha : 0 < a) (hf : Gauge f) :
    ∀ᶠ D in atTop, MistOK a f D := by
  obtain ⟨r,hr,h⟩ := mist_zone ha hf
  filter_upwards [eventually_gt_atTop 0,tendsto_inv_atTop_zero.eventually_lt_const hr]
    with D hD g using ⟨ha,hD,hf.1,h _ (by rw [abs_of_pos (by positivity)]; exact g.le)⟩


lemma shift_limit (ha : 0 < a) (hf : Gauge f) :
    Tendsto (shift a f) atTop (𝓝 (expAvg a f)) := by
  obtain ⟨r,hr,h⟩ := mist_zone ha hf
  let s (t x : ℝ) := slope (mist a f x) 0 t
  have hz := h 0 (by simpa using hr.le)
  have ii (t) (ht : |t| ≤ r) : IntegrableOn (s t) (Set.Ioi (0:ℝ)) := by
    simp only [s,slope_def_field]
    exact ((h _ ht).sub hz).div_const _
  have b : ∀ᶠ D : ℝ in atTop, 0 < D⁻¹ ∧ |D⁻¹| ≤ r := by
    filter_upwards [eventually_gt_atTop 0,tendsto_inv_atTop_zero.eventually_lt_const hr] with D hD g
    exact ⟨by positivity, by rw [abs_of_pos (by positivity)]; exact g.le⟩
  suffices Tendsto (fun D : ℝ => ∫ x in Set.Ioi (0:ℝ), s D⁻¹ x) atTop (𝓝 (expAvg a f)) by
    apply this.congr'
    filter_upwards [b] with D g
    simp [s,slope_def_field,integral_mul_const,integral_sub (h _ g.2) hz,mist_zero ha,shift,mean]
    ring
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => max |s (-r) x| |s r x|) (b.mono fun _ g => (ii _ g.2).aestronglyMeasurable) ?_ ?_ ?_
  · filter_upwards [b] with D g
    refine .of_forall fun x => ?_
    have m := (convex_mist (f:=f) ha x).slope_mono (Set.mem_univ 0)
    exact abs_le_max_abs_abs
      (m ⟨trivial,neg_ne_zero.mpr hr.ne'⟩ ⟨trivial,g.1.ne'⟩ (abs_le.mp g.2).1)
      (m ⟨trivial,g.1.ne'⟩ ⟨trivial,hr.ne'⟩ (abs_le.mp g.2).2)
  · exact (ii _ (by simp [abs_of_pos hr])).abs.sup (ii _ (by simp [abs_of_pos hr])).abs
  · refine .of_forall fun x => ?_
    have d : HasDerivAt (mist a f x) (a * Real.exp (-a*x) * f x) 0 := by
      simpa [-neg_mul,mul_assoc] using!
        ((((hasDerivAt_id' 0).mul_const (f x)).const_add (-a*x)).exp.const_mul a)
    exact d.tendsto_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      b.mono fun _ g => g.1.ne'⟩)

lemma stair_sum {t : ℝ} (ht : 0 < t) {n : ℕ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 0)) (nn : ∀ x, 0 ≤ g x)
    (p : Fin n → ℝ)
    (h : ∀ j x, j.val / t < x → x ≤ (j.val + 1)/t → p j ≤ g x) :
    (∑ j, p j / t) ≤ ∫ x in Set.Ioi 0, g x := by
  let s (j : Fin n) := Set.Ioc (j.val/t) ((j.val+1)/t)
  have sub (j) : s j ⊆ Set.Ioi 0 := fun _ hx => lt_of_le_of_lt (by positivity) hx.1
  have dis {j k : Fin n} (h : j < k) : Disjoint (s j) (s k) :=
    Set.Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right
      (by exact_mod_cast (show j.val + 1 ≤ k.val from h)) ht.le)
  refine le_trans ?_ (setIntegral_mono_set (s:=⋃ i, s i) hg (.of_forall nn)
    (.of_forall (Set.iUnion_subset sub)))
  rw [integral_iUnion_fintype (fun _ => measurableSet_Ioc)
    (fun _ _ h => (lt_or_gt_of_ne h).elim dis fun h => (dis h).symm)
    (fun j => hg.mono_set (sub j))]
  refine Finset.sum_le_sum fun j _ => le_trans ?_
    (setIntegral_mono_on (f:=fun _ => p j) (integrableOn_const (by simp))
      (hg.mono_set (sub j)) measurableSet_Ioc (fun x hx => h _ x hx.1 hx.2))
  rw [setIntegral_const, Real.volume_real_Ioc, add_div, add_sub_cancel_left,
    max_eq_left (by positivity), smul_eq_mul,one_div,inv_mul_eq_div]

def raw (a D : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  -D*a*x + f x

def pool (a D : ℝ) (f : ℝ → ℝ) (r t d : ℝ) :=
  ∑ j : Segment (r*t), Real.exp (raw a D f (j.val/t) / d)


variable {ι : Type*} {l : Filter ι} {t d : ι → ℝ} {r ε : ℝ}


lemma mist_sum (h : MistOK a f D) (hr : 0 ≤ r) (hε : 0 < ε)
    (ht : Tendsto t l atTop) (hd : Tendsto d l (𝓝 D)) :
    ∀ᶠ i in l, a * pool a D f r (t i) (d i) / t i ≤ Real.exp ε * mean a f D := by
  obtain ⟨ha,hD,hf,hg⟩ := h
  have hs : Set.Icc (D/2) (D+1) ∈ 𝓝 D :=
    Icc_mem_nhds (half_lt_self hD) (lt_add_one _)
  have cf : ContinuousOn (fun z : ℝ × ℝ => raw a D f z.1 / z.2)
      (Set.Icc 0 (r+1) ×ˢ Set.Icc (D/2) (D+1)) := by
    refine ContinuousOn.div ?_ continuousOn_snd
      (fun _ hx => ((half_pos hD).trans_le hx.2.1).ne')
    exact ((continuousOn_const.mul continuousOn_fst).add
      (hf.comp continuousOn_fst (fun _ hx => hx.1.1)))
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous cf) ε hε
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ((tendsto_const_nhds (x:=1)).div_atTop ht).eventually_lt_const hδ, hd.eventually hs,
    Metric.tendsto_nhds.mp hd δ hδ] with i ht hit hd hdi
  rw [mean, ← integral_const_mul, pool, Finset.mul_sum, Finset.sum_div]
  refine stair_sum (by positivity) (hg.const_mul _) (fun _ => by unfold mist; positivity) _ ?_
  intro j x lo hi
  rw [add_div] at hi
  have j0 : 0 ≤ j.val / t i := by positivity
  have j1 : j.val / t i ≤ r := (div_le_iff₀ (by positivity)).mpr (seg_le (by positivity) j)
  have x1 := hi.trans (add_le_add j1 ((one_div_le_one_div_of_le zero_lt_one ht).trans_eq (one_div_one)))
  have b := u (j.val/t i,d i) ⟨⟨j0,lo.le.trans x1⟩,hd⟩
    (x,D) ⟨⟨j0.trans lo.le,x1⟩,mem_of_mem_nhds hs⟩
    (by rw [Prod.dist_eq]; exact max_lt (Real.dist_eq .. ▸ abs_lt.mpr (by dsimp; constructor <;> linarith)) hdi)
  dsimp at b
  rw [mist,mul_left_comm (Real.exp ε), ← Real.exp_add,
    show -a*x + D⁻¹*f x = raw a D f x / D by unfold raw; field_simp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (sub_le_iff_le_add.mp (le_trans (le_abs_self _) b.le))) ha.le

def span (a t : ℝ) := Real.log t - Real.log a


lemma mist_log (h : MistOK a f D) (hr : 0 ≤ r) (hε : 0 < ε)
    (ht : Tendsto t l atTop) (hd : Tendsto d l (𝓝 D))
    (hw : Tendsto (fun i => (d i - D) * Real.log (t i)) l (𝓝 0)) :
    ∀ᶠ i in l, d i * Real.log (pool a D f r (t i) (d i)) ≤
      D * span a (t i) + shift a f D + ε := by
  let s c := Real.exp c * mean a f D - 1
  have hs : Continuous s := by unfold s; fun_prop
  have le : D * s 0 < shift a f D + ε := by simpa [s,shift]
  obtain ⟨c,hc,hc'⟩ := ((show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin).and
    (((hs.tendsto 0).const_mul D).mono_left nhdsWithin_le_nhds |>.eventually_lt_const le)).exists
  have l := (hd.mul_const (s c)).add (hw.sub ((hd.sub_const D).mul_const (Real.log a)))
  rw [sub_self,zero_mul,sub_zero,add_zero] at l
  filter_upwards [l.eventually_lt_const hc', mist_sum h hr hc ht hd, hd.eventually_const_lt h.2.1,
    ht.eventually (eventually_gt_atTop 0)] with i hi sum pos ht
  have ha := h.1
  have hp : 0 < pool a D f r (t i) (d i) := by unfold pool; positivity
  have hb := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha hp) ht)
  rw [Real.log_div (by positivity) ht.ne',Real.log_mul ha.ne' hp.ne'] at hb
  unfold span
  dsimp [s] at hi
  linear_combination d i * hb + d i * sum + hi.le

lemma pool_zero (t d : ℝ) (hd' : 0 < d) :
    d * Real.log (pool a D f 0 t d) = f 0 := by
  unfold pool Segment
  rw [zero_mul,Nat.floor_zero]
  simp [raw]
  field_simp
