module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatSupercaloricBarrier
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatRadialBarriers

/-!
# Comparison on the whole plane
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

variable {k : Kind} {m : Face k}

def plume (q : k.Plane) (a s r t : ℝ) (x) := Real.exp (r*(t-s)) * halo q a x

lemma heatBarrier_pos (q : k.Plane) (a s r t) (x) : 0 < plume q a s r t x :=
  mul_pos (Real.exp_pos _) (halo_pos ..)

lemma heatBarrier_ge (q : k.Plane) {a s r t} (hr : 0 ≤ r) (ht : s ≤ t) (x) :
    halo q a x ≤ plume q a s r t x :=
  le_mul_of_one_le_left (halo_pos ..).le
    (Real.one_le_exp (mul_nonneg hr (sub_nonneg.mpr ht)))

lemma Grade.heatBarrier_jet [Keel] {q a s r t x} (ha : 0 ≤ a) :
    Grade m (plume q a s r) t x ((r-rate a)*plume q a s r t x) := by
  obtain ⟨h,e⟩ := m.radialWeight_jet q x ha
  let f (t : ℝ) := Real.exp (r*(t-s))
  have d : HasDerivAt f (f t * r) t := by
    simpa using (((hasDerivAt_id' t).sub_const s).const_mul r).exp
  refine ⟨(d.continuousAt.comp (x := (t,x)) continuousAt_fst).mul (h.cont.comp (x := (t,x)) continuousAt_snd),
    h.smul _,_,d.mul_const (halo q a x),?_⟩
  change m.lap (f t • halo q a) x + _ * (f t * halo q a x) ≤ _
  rw [Face.lap_smul h]
  linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ f t from (Real.exp_pos _).le)]

lemma Grade.heatBarrier_zero [Keel] {q a s t x} (ha : 0 ≤ a) :
    Grade m (plume q a s (rate a)) t x 0 :=
  (Grade.heatBarrier_jet ha).mono (by simp)

structure GlobalSubsolution (m : Face k) (D : ℝ → k.Plane → ℝ) : Prop extends Sketch m univ D where
  nn : ∀ t ≥ 0, ∀ x, 0 ≤ D t x
  growth (q : k.Plane) (T : ℝ) : ∃ r ≥ 0, ∃ B ≥ 0, ∀ t ∈ Icc 0 T, ∀ x,
    (∫ y in closedBall x 1, D t y ∂m.g.area) ≤ B * halo q r x

namespace GlobalSubsolution
variable [Keel] {D} (h : GlobalSubsolution m D) (p : RadialKernel m) {q : k.Plane}
include h

lemma wind {t} (ht : 0 ≤ t) (x) : p.wind x (D t) :=
  letI := Keel.proper k
  h.int (subset_univ _) (isCompact_closedBall ..) t ht

lemma growth_avg (q : k.Plane) (hp : p.radius ≤ 1) (T : ℝ) :
    ∃ r ≥ 0, ∃ B ≥ 0, ∀ t ∈ Icc 0 T, ∀ x, p.avg (D t) x ≤ B * halo q r x := by
  have := Keel.proper k
  obtain ⟨r,hr,B,hb,e⟩ := h.growth q T
  refine ⟨r,hr,p.high*B,mul_nonneg p.high_nn hb,fun t ht x => ?_⟩
  rw [p.avg_on (closedBall_subset_closedBall hp),mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (e t ht x) p.high_nn)
  have i := h.int (subset_univ _) (isCompact_closedBall x 1) t ht.1
  rw [mul_comm, ←integral_mul_const]
  exact integral_mono (i.mul_continuousOn (p.cont_right x).continuousOn (isCompact_closedBall ..))
    (i.integrable.mul_const _) (fun y => mul_le_mul_of_nonneg_left (p.bound _) (h.nn t ht.1 y))

lemma broad {H : ℝ → k.Plane → ℝ} {b s t : ℝ} (hp : p.radius ≤ 1)
    (hs : 0 ≤ s) (ht : s ≤ t)
    (hg : ∀ u ∈ Icc s t, ∀ x, Grade m H u x 0)
    (hb : ∀ u ∈ Icc s t, ∀ x, -b ≤ H u x)
    (hs₀ : ∀ x, p.avg (D s) x ≤ H s x) (q) :
    p.avg (D t) q ≤ H t q := by
  have := Keel.proper k
  obtain ⟨r,hr,B,hB,e⟩ := h.growth_avg p q hp t
  let f := plume q (r+2) s (rate (r+2))
  have tend : Tendsto (fun ε => H t q + ε * f t q) (𝓝[>] 0) (𝓝 (H t q)) := by
    have id : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (id.mul_const (f t q)).const_add (H t q)
  apply ge_of_tendsto tend
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  let R := (B + |b|) / ε
  let P := closedBall q R
  have c := isCompact_closedBall q R
  have reach y (hy : y ∈ P) := closedBall_subset_cthickening hy p.radius
  refine SmoothSubsolution.compare (H := fun u x => H u x + ε * f u x) hs c
    (fun _ hx => h.toSketch.smoothSubsolution (subset_univ _) c.cthickening p
      ((eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hx)).mono reach))
    ((h.toSketch.avg_cont (subset_univ _) c.cthickening p c reach).mono
      (prod_mono (fun _ hu => hs.trans hu.1) .rfl))
    (fun u hu x _ => ((hg u hu x).add
      ((Grade.heatBarrier_zero (by linarith)).mul he.le)).mono (by simp)) ?_
    (right_mem_Icc.mpr ht) (mem_closedBall_self (by unfold R; positivity))
  intro u hu x _ w
  rcases w with w|w
  · rw [w]
    exact (hs₀ x).trans (le_add_of_nonneg_right (mul_nonneg he.le (heatBarrier_pos ..).le))
  · apply (e u ⟨hs.trans hu.1,hu.2⟩ x).trans
    have far : R ≤ dist q x := by
      rw [dist_comm]
      exact le_of_not_gt fun d => w (ball_subset_interior_closedBall d)
    have v := (div_le_iff₀ he).mp (far.trans ((show dist q x ≤ 1 + dist q x ^ 2 by
      nlinarith [sq_nonneg (dist q x - 1)]).trans (radialWeight_two q x)))
    have v' := mul_le_mul_of_nonneg_right v (halo_pos q r x).le
    have k : halo q r x * halo q 2 x ≤ f u x := by
      rw [←radialWeight_mul]
      exact heatBarrier_ge _ (rate_nonneg (by linarith)) hu.1 _
    linarith [mul_le_mul_of_nonneg_left k he.le,hb u hu x,
      (le_abs_self b).trans (le_mul_of_one_le_right (abs_nonneg b) (radialWeight_one q hr x))]

lemma center {a b c s t} (hp : p.radius ≤ 1) (hs : 0 ≤ s) (ht : s ≤ t)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (he : ∀ᵐ x ∂m.g.area, D s x ≤ c * halo q a x + b) :
    p.avg (D t) q ≤ (c * Real.exp (a*p.radius)) * Real.exp (rate a*(t-s)) + b := by
  let C := c * Real.exp (a*p.radius)
  have nn : 0 ≤ C := mul_nonneg hc (Real.exp_pos _).le
  suffices p.avg (D t) q ≤ C * plume q a s (rate a) t q + b by
    simpa [plume] using this
  refine h.broad p (H := fun u x => C * plume q a s (rate a) u x + b) (b := -b)
    hp hs ht (fun _ _ _ =>
      (((Grade.heatBarrier_zero ha).mul nn).add (.const _)).mono (by simp))
    (fun _ _ _ => by
      rw [neg_neg]
      exact le_add_of_nonneg_left
        (mul_nonneg nn (heatBarrier_pos ..).le)) ?_ q
  intro x
  apply p.avg_bound (h.wind p hs x)
  filter_upwards [he] with y hy hxy
  apply hy.trans
  simp only [plume,sub_self,mul_zero,Real.exp_zero,one_mul]
  unfold C
  linarith [mul_le_mul_of_nonneg_left (radialWeight_shift q (r := p.radius) ha x y
    (by rw [dist_comm]; exact mem_closedBall.mp hxy)) hc]

lemma sharp [QuotientMetricLaws] {a b c s t} (hs : 0 ≤ s) (ht : s ≤ t) (hq : ContinuousAt (D t) q)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (he : ∀ᵐ x ∂m.g.area, D s x ≤ c * halo q a x + b) :
    D t q ≤ c * Real.exp (rate a*(t-s)) + b := by
  by_contra! w
  obtain ⟨z,hz,hqz⟩ := exists_between w
  obtain ⟨δ,hd,l⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hq (Ici_mem_nhds hqz))
  let f r := c * Real.exp (a*r) * Real.exp (rate a*(t-s)) + b
  have g : ContinuousWithinAt f (Ioi 0) 0 := by unfold f; fun_prop
  obtain ⟨r,⟨hr,e⟩,w'⟩ := ((eventually_mem_set.mpr
    (Ioc_mem_nhdsGT (lt_min hd one_pos))).and
    (g.tendsto.eventually (eventually_lt_nhds (show f 0 < z by simpa [f] using hz)))).exists
  obtain ⟨p,rfl⟩ := puff m hr
  apply w'.not_ge
  refine le_trans ?_ (h.center p (le_min_iff.mp e).2 hs ht ha hc he)
  exact p.avg_lower (h.wind p (hs.trans ht) q) (Eventually.of_forall fun y hy =>
    l (closedBall_subset_closedBall (le_min_iff.mp e).1 hy))

end GlobalSubsolution
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
