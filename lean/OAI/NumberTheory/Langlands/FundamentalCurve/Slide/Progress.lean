module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Monetize

/-!
# Progression to the limit

Take sweep gaps to infinity. Use either fixed step (charged) or vanishing
step (plain). Send smoothing radius to zero on a slower outer filter.
This gives good control on smoothed balances and their spatial derivatives.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology MeasureTheory Set

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {ι : Type*} {l : Filter ι}

namespace Mist

variable (m : Mist (E × ℝ))

lemma deriv_blur (f : E → ℝ) (hf : Continuous f) (x v : E) (t : ℝ) :
    HasDerivAt (fun t => m.blur (x+t • v) f) (m.partialX (x+t • v) v f) t :=
  m.deriv_at (f := fun t z => f (x+t • v+z.1)) t (by fun_prop) (v,0)
    fun a z => by simp [add_smul,add_assoc, add_comm (a • v)]

lemma partial_quad (q : Quad E) (x v) :
    m.partialX x v q = m.blur x (fun y => q.cross y v) := by
  have h := m.deriv_blur q (by fun_prop) x v 0
  rw [zero_smul,add_zero] at h
  refine h.unique ?_
  have e : HasDerivAt (fun t : ℝ => m.blur x (fun y => q (y+t • v)))
      (m.blur x (fun y => q.cross y v + 2*q v*0)) 0 :=
    m.control.deriv (f' := fun t z => q.cross (x+z.1) v + 2*q v*t) _
      (by fun_prop) fun t z => q.deriv (x+z.1) v t
  simpa only [blur, add_right_comm x _ (_ • v), mul_zero, add_zero] using e

lemma blur_mono (x : E) {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y ∈ closedBall x m.r, f y ≤ g y) : m.blur x f ≤ m.blur x g := by
  apply m.mono (by fun_prop) (by fun_prop)
  intro z hz
  apply h
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  exact (pair_fst z).trans (by simpa using hz)

variable [FiniteDimensional ℝ E]

lemma attain (x : E) {f : E → ℝ} (hf : Continuous f) :
    m.blur x f ∈ f '' closedBall x m.r := by
  have hK := isCompact_closedBall x m.r
  have hn : (closedBall x m.r).Nonempty := ⟨x,mem_closedBall_self m.pos.le⟩
  obtain ⟨a,ha,la⟩ := hK.exists_isMinOn hn hf.continuousOn
  obtain ⟨b,hb,ub⟩ := hK.exists_isMaxOn hn hf.continuousOn
  refine (convex_closedBall ..).isPreconnected.intermediate_value ha hb hf.continuousOn ⟨?_,?_⟩
  · rw [← m.blur_const x (f a)]
    exact m.blur_mono x continuous_const hf (fun _ h => la h)
  · rw [← m.blur_const x (f b)]
    exact m.blur_mono x hf continuous_const (fun _ h => ub h)

/-- For taking limits of blurred quantities, replace by evaluation at a
nearby point. -/
lemma nearby {μ : ι → Mist (E × ℝ)} (hr : Tendsto (fun i => (μ i).r) l (𝓝 0))
    {x : ι → E} {z} (hx : Tendsto x l (𝓝 z)) {f : ι → E → ℝ} (hf : ∀ i, Continuous (f i)) :
    ∃ y, Tendsto y l (𝓝 z) ∧ ∀ i, (μ i).blur (x i) (f i) = f i (y i) := by
  choose y d e using fun i => (μ i).attain (x i) (hf i)
  have h := hr.add (tendsto_iff_dist_tendsto_zero.mp hx)
  rw [add_zero] at h
  exact ⟨y,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => (dist_triangle _ _ _).trans
      (add_le_add (mem_closedBall.mp (d i)) le_rfl)) h), fun i => (e i).symm⟩

theorem tendsto_blur {μ : ι → Mist (E × ℝ)} (hr : Tendsto (fun i => (μ i).r) l (𝓝 0))
    {x : ι → E} {z} (hx : Tendsto x l (𝓝 z)) {f : E → ℝ} (hf : Continuous f) :
    Tendsto (fun i => (μ i).blur (x i) f) l (𝓝 (f z)) := by
  obtain ⟨y,hy,e⟩ := nearby hr hx (fun _ => hf)
  exact (hf.continuousAt.tendsto.comp hy).congr fun i => (e i).symm

def light (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Filter (Mist (E × ℝ)) :=
  comap Mist.r (𝓝[>] 0)

instance : (light E).NeBot :=
  comap_neBot fun _t ht => by
    obtain ⟨r,h,hr⟩ := ((eventually_mem_set.mpr ht).and self_mem_nhdsWithin).exists
    obtain ⟨m,e⟩ := exists_mist (E × ℝ) r hr
    exact ⟨m,e.symm ▸ h⟩

omit [FiniteDimensional ℝ E] in
theorem tendsto_light : Tendsto Mist.r (light E) (𝓝 0) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

end Mist

structure Stage (G : Game E n) where
  m : Mist (E × ℝ)
  s : Sweep G

namespace Game

variable (G : Game E n)

def schedule (T z : ℝ) : Sweep G where
  k := max 1 z
  hk := zero_le_one.trans (le_max_left ..)
  s := if 0 < T then T else (((max 1 z)⁻¹)^2)^2
  hs := by split_ifs <;> positivity

def later (T : ℝ) : Filter (Sweep G) := atTop.map (G.schedule T)

/-- First run the sweep to its limit; on a slower scale shrink the spatial
smoothing kernel. -/
def progress (T : ℝ) : Filter (Stage G) :=
  ((Mist.light E).curry (G.later T)).map (fun d => ⟨d.1,d.2⟩)

instance [FiniteDimensional ℝ E] (T : ℝ) : (G.progress T).NeBot := by
  have : (G.later T).NeBot := by unfold later; infer_instance
  constructor
  intro e
  have hs : ∀ᶠ _ in G.progress T, False := by simp [e]
  rw [progress,eventually_map,eventually_curry_iff] at hs
  obtain ⟨m,hm⟩ := hs.exists
  obtain ⟨S,h⟩ := hm.exists
  exact h

lemma prog_m (T) : Tendsto Stage.m (G.progress T) (Mist.light E) :=
  fun _ h => eventually_map.mpr (eventually_curry_iff.mpr
    ((eventually_mem_set.mpr h).mono fun _ hm => Eventually.of_forall fun _ => hm))

lemma prog_s (T) : Tendsto Stage.s (G.progress T) (G.later T) :=
  fun b h => by
    change ∀ᶠ j in G.progress T, j.s ∈ b
    rw [progress,eventually_map,eventually_curry_iff]
    exact Eventually.of_forall fun _ => h

lemma later_k (T) : Tendsto Sweep.k (G.later T) atTop := by
  apply Filter.tendsto_atTop.2
  exact fun b => eventually_map.mpr ((eventually_ge_atTop b).mono fun z hz =>
    hz.trans (le_max_right ..))

lemma later_s {T} (h : 0 < T) : ∀ᶠ s in G.later T, s.s = T :=
  eventually_map.mpr (Eventually.of_forall fun _ => ite_eq_left h)

lemma later_plain : ∀ᶠ s in G.later 0, s.s = ((s.k⁻¹)^2)^2 :=
  eventually_map.mpr (Eventually.of_forall fun _ => ite_eq_right (lt_irrefl _))

lemma later_s_zero : Tendsto Sweep.s (G.later 0) (𝓝 0) := by
  have v := ((G.later_k 0).inv_tendsto_atTop.pow 2).pow 2
  rw [show ((0:ℝ)^2)^2 = 0 by norm_num] at v
  exact v.congr' (G.later_plain.mono fun _ h => h.symm)

lemma later_far (T) : Tendsto (fun S => S.k - S.s) (G.later T) atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  rw [later,eventually_map]
  filter_upwards [eventually_ge_atTop (b+max T 1)] with z hz
  simp only [schedule]
  rw [le_sub_iff_add_le]
  refine le_trans (add_le_add le_rfl ?_) (hz.trans (le_max_right ..))
  split_ifs
  · exact le_max_left ..
  · refine le_trans ?_ (le_max_right ..)
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (le_max_left ..)))

variable (T : ℝ)

lemma prog_r : Tendsto (fun j => j.m.r) (G.progress T) (𝓝 0) :=
  Mist.tendsto_light.comp (G.prog_m T)

lemma prog_k : Tendsto (fun j => j.s.k) (G.progress T) atTop :=
  (G.later_k T).comp (G.prog_s T)

variable {G T}

lemma skew_limit {s : ι → Sweep G} (hs : Tendsto s l (G.later T))
    {x : ι → E} {z} (hx : Tendsto x l (𝓝 z)) (i) :
    Tendsto (fun j => (s j).skew i (x j)) l (𝓝 0) :=
  squeeze_zero_norm (fun j => (s j).skew_bound _ _) (G.tendsto_tail hx ((G.later_far T).comp hs))

lemma bal_limit {s : ι → Sweep G} (hs : Tendsto s l (G.later T))
    {x : ι → E} {z} (hx : Tendsto x l (𝓝 z)) (i g) :
    Tendsto (fun j => (s j).bal i (x j) g) l (𝓝 (G.Y i z - G.m i*g)) := by
  have c : Continuous (fun x => G.Y i x) := by fun_prop
  rw [← zero_add (G.Y i z)]
  exact (((skew_limit hs hx i).add (c.continuousAt.tendsto.comp hx)).sub
    tendsto_const_nhds).congr fun j => by simp [Sweep.skew]; exact ((s j).bal_eq ..).symm

variable [FiniteDimensional ℝ E]

lemma blur_bal {s : ι → Stage G} (hs : Tendsto s l (G.progress T))
    {x : ι → E} {z} (hx : Tendsto x l (𝓝 z)) (i g) :
    Tendsto (fun j => (s j).m.blur (x j) (fun w => (s j).s.bal i w g))
      l (𝓝 (G.Y i z - G.m i*g)) := by
  obtain ⟨y,hy,e⟩ := Mist.nearby (μ := fun j => (s j).m) (f := fun j w => (s j).s.bal i w g)
    ((G.prog_r T).comp hs) hx (by intro; fun_prop)
  exact (bal_limit ((G.prog_s T).comp hs) hy i g).congr fun j => (e j).symm

private lemma partial_small (i : Fin n) (z v : E) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in G.progress T, ∀ x ∈ closedBall z 1,
      |j.m.partialX x v (j.s.skew i)| < ε := by
  rw [progress,eventually_map,eventually_curry_iff]
  apply Eventually.of_forall
  intro m
  obtain ⟨C,hC,h⟩ := (m.dc (v,0)).bound
  let b := ε/(C+1)
  have hb : 0 < b := by unfold b; positivity
  have ev : ∀ᶠ s in G.later T, ∀ y ∈ closedBall z (1+m.r), |s.skew i y| ≤ b := by
    refine on_compact (isCompact_closedBall ..) fun y _ => ?_
    have ht := skew_limit (l := (G.later T) ×ˢ 𝓝 y) tendsto_fst tendsto_snd i
    exact ht.abs.eventually (ge_mem_nhds (by simpa using hb))
  filter_upwards [ev] with s hsmall
  intro x hx
  have c : C*b < ε := by
    have : b * (C+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [this,hb]
  refine lt_of_le_of_lt (h (fun u => s.skew i (x+u.1)) (by unfold Sweep.skew; fun_prop)
    b hb.le (fun u hu => hsmall _ ?_)) c
  rw [mem_closedBall,add_comm (1:ℝ)]
  refine (dist_triangle _ x _).trans (add_le_add ?_ (mem_closedBall.mp hx))
  rw [dist_eq_norm,add_sub_cancel_left]
  exact (pair_fst u).trans (by simpa using hu)

/-- Passage for the spatial derivative of balance. -/
lemma partial_bal {s : ι → Stage G} (hs : Tendsto s l (G.progress T))
    {x : ι → E} {z} (hx : Tendsto x l (𝓝 z)) (i g v) :
    Tendsto (fun j => (s j).m.partialX (x j) v (fun w => (s j).s.bal i w g))
      l (𝓝 ((G.Y i).cross z v)) := by
  have h0 : Tendsto (fun j => (s j).m.partialX (x j) v ((s j).s.skew i)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hs.eventually (partial_small i z v he),
      hx (closedBall_mem_nhds _ zero_lt_one)] with j hj h
    simpa using hj _ h
  rw [← zero_add ((G.Y i).cross z v)]
  refine (h0.add (Mist.tendsto_blur (μ := fun j => (s j).m)
    (f := fun y => (G.Y i).cross y v) ((G.prog_r T).comp hs) hx (by fun_prop))).congr ?_
  intro j
  have e : (fun y => (s j).s.bal i y g) =
      (fun y => (s j).s.skew i y + G.Y i y - G.m i*g) :=
    funext fun y => by simp [Sweep.skew]; exact (s j).s.bal_eq ..
  rw [e,Abacus.sub,Abacus.add,(s j).m.partial_quad,
    show (s j).m.partialX (x j) v (fun _ => G.m i*g) = 0 from (s j).m.d_const ..,
    sub_zero]
