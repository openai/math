module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.VaryingLevels
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SignedDistance

/-!
# Deletion

Simultaneous insertion estimate. As in §C6:
the drained fees converge to those after deletion because
a scalar solution controls the change in fluxes along an interpolation
from constant data. Here use reciprocity for those very small ports;
compare also MeshGluing.Reciprocity on the other side of this dependency.

Also FluxComparison step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

variable [IsSurface S] [CompactSpace S] [IsSurface T] [CompactSpace T]
  [MeromorphicJets.ImmersionExistence]
  {ι κ : Type} {P : ι → Port S} {Q : κ → Port T}
  {X : Type*} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X]

theorem Legal.squeeze [Finite ι] [Finite κ] (hp : Legal P) (hq : Legal Q)
    {a : ι → X} {f : S → X} (hf : Filled P a f)
    {b : κ → X} {g : T → X} (hg : Filled Q b g)
    {d : ι → ℝ} {r : S → ℝ} (hr : Filled P d r)
    {i : ι} {j : κ} (he : a i = b j)
    {w : ℝ} (hw : Width P i w) (hw' : Width Q j w)
    {C : ℝ} (h : ∀ z, dist (f ((P i).read w z)) (g ((Q j).read w z)) ≤ C * r ((P i).read w z))
    (y : X) {V : ℝ} (hv : dist (a i) y ≤ V) :
    |flux f (P i) (a i) y - flux g (Q j) (b j) y| ≤
      V * C * (influx P d i + 2 * Real.pi / w * d i) := by
  refine (rim_flux hp hq hf hg hw hw' he y).trans ?_
  have k := integral_mono_of_nonneg (.of_forall fun _ => dist_nonneg)
    (loop_integrable (continuous_const.mul (hr.continuous.comp (hw.continuous_rim le_rfl))))
    (.of_forall h)
  have hw0 := hw.pos
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hv (by positivity)) k
    (integral_nonneg fun _ => dist_nonneg) (mul_nonneg (dist_nonneg.trans hv) (by positivity))).trans_eq ?_
  rw [rim_influx hp hr hw, integral_sub _ (integrable_const _)]
  · simp [integral_const_mul]; ring
  · exact loop_integrable (hr.continuous.comp (hw.continuous_rim le_rfl))

variable [Fresh]

open Classical in
private theorem rough_flux [Fintype ι] [Fintype κ]
    (hp : Legal P) {k : κ → ι} (hk : Function.Injective k)
    {w : ℝ} (hw : ∀ i, i ∉ range k → Width P i w) (hw0 : 0 < w)
    {a : ι → X} {p : X} {D : ℝ} (hD : 0 ≤ D) (hb : ∀ i, dist (a i) p ≤ D)
    (y : ι → X) {V : ℝ} (hv : 0 ≤ V) (hy : ∀ i, dist (a i) (y i) ≤ V) :
    ∃ f g, Filled P a f ∧ Filled (P ∘ k) (a ∘ k) g ∧
      |(∑ i, flux f (P i) (a i) (y i)) -
        (∑ j, flux g (P (k j)) (a (k j)) (y (k j)))| ≤
        V * (Fintype.card ι * (8 * Real.pi * D / w)) := by
  have q := hp.comp hk
  obtain ⟨f,hf,bf⟩ := hp.ball hD hb
  obtain ⟨g,hg,bg⟩ := q.ball (a := a ∘ k) hD (fun j => hb (k j))
  refine ⟨f,g,hf,hg,?_⟩
  let d (i) := if i ∈ range k then 0 else D+D
  obtain ⟨u,hu,bu⟩ := hp.ball (a := d) (b := D) hD (by
    intro i; unfold d; split <;> simp [Real.dist_eq, abs_of_nonneg hD])
  have dif (x) (hx : x ∈ bay P) : dist (f x) (g x) ≤ u x := by
    -- compare as in `Filled.compare`
    have sub : ocean P ⊆ ocean (P ∘ k) :=
      fun _ h => mem_ocean.mpr fun _ => mem_ocean.mp h _
    refine sub_nonpos.mp (((hf.weakHarmonic.sh_dist (hg.weakHarmonic.mono sub)).sub hu.weakHarmonic).le_ocean hp
      ((hf.continuous.dist hg.continuous).sub hu.continuous) (fun i x hx => ?_) x hx)
    rw [hu.eq i hx, sub_nonpos]
    unfold d
    split
    · rename_i hi
      obtain ⟨j,rfl⟩ := hi
      rw [hf.eq (k j) hx,hg.eq j hx,Function.comp_apply,dist_self]
    · exact (dist_triangle_right _ _ p).trans (add_le_add (bf x) (bg x))
  let F (i) := flux f (P i) (a i) (y i)
  let G (i) := flux g (P i) (a i) (y i)
  let M (i) := influx P d i + 8 * Real.pi * D / w
  have old (j) : |F (k j) - G (k j)| ≤ V * M (k j) := by
    obtain ⟨t,ht,H⟩ := hp.buffer
    have H' : Legal (puff (P ∘ k) t) := H.comp hk
    have a₀ := H.width ht (k j)
    refine (hp.squeeze q hf hg hu (i := k j) (j := j) rfl a₀ (H'.width ht j) (C := 1)
      (fun z => by rw [one_mul]; exact dif _ (a₀.read_bay le_rfl z)) _ (hy (k j))).trans ?_
    rw [mul_one,show d (k j) = 0 from ite_eq_left (mem_range_self j),mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hv
  have fresh (i) (hi : i ∉ range k) : |F i| ≤ V * M i := by
    have hm := (Fresh.scalar hp).bound hu (hw i hi) (M := D+D) (fun z => by
      rw [← Real.dist_eq]
      exact (dist_triangle_right _ _ D).trans (add_le_add
        (by unfold d; rw [ite_eq_right hi]; simp [abs_of_nonneg hD]) (bu _)))
    refine (hf.flux_bound hp (hw i hi)
      (fun z => (dist_triangle_right _ _ p).trans (add_le_add (hb i) (bf _))) _).trans ?_
    calc
      _ = dist (a i) (y i) * (2*Real.pi*(D+D)/w) := by ring
      _ ≤ V * M i := mul_le_mul (hy i)
        (by unfold M; linear_combination (abs_le.mp hm).1) (by positivity) hv
  change |(∑ i, F i) - ∑ j, G (k j)| ≤ _
  rw [← Finset.sum_image (f := G) hk.injOn,
    show Finset.univ.image k = Finset.univ.filter (· ∈ range k) by ext; simp,
    Finset.sum_filter, ← Finset.sum_sub_distrib]
  have e : (∑ i, influx P d i) = 0 := by
    simpa [tsum_fintype] using (Fresh.scalar hp).balance d
  refine (Finset.abs_sum_le_sum_abs ..).trans <|
    (Finset.sum_le_sum (g := fun i => V * M i) (fun i _ => ?_)).trans_eq ?_
  · split
    · rename_i hi; obtain ⟨j,rfl⟩ := hi; exact old j
    · rw [sub_zero]; exact fresh i ‹_›
  · simp [M,← Finset.mul_sum,Finset.sum_add_distrib,e]

variable [Nonempty X] [PureSpace X]

private theorem rough [Fintype ι] [Fintype κ]
    (hp : Legal P) {k : κ → ι} (hk : Function.Injective k)
    {w : ℝ} (hw : ∀ i, i ∉ range k → Width P i w) (hw0 : 0 < w)
    {a : ι → X} {p : X} {D : ℝ} (hD : 0 ≤ D) (hb : ∀ i, dist (a i) p ≤ D) :
    dist (fee P a) (fee (P ∘ k) (a ∘ k)) ≤ D * (Fintype.card ι * (8 * Real.pi * D / w)) := by
  have q := hp.comp hk
  rw [Real.dist_eq]
  conv_lhs =>
    arg 1
    congr
    · rw [← sub_zero (fee P a), ← (hp.prices X).const p]
    · rw [← sub_zero (fee (P ∘ k) (a ∘ k)), ← (q.prices X).const p]
  refine (hp.prices X).compare q fun t ht => ?_
  rw [← mul_assoc]
  simp_rw [tsum_fintype]
  have hv := sub_nonneg.mpr ht.2.le
  have e (i) := (dist_comm p _).le.trans (hb i)
  exact rough_flux hp hk hw hw0 hD (a := slide (fun _ => p) a t) (p := p)
    (fun i => by
      rw [slide, dist_chord_left, coe_step ⟨ht.1,ht.2.le⟩]
      exact (mul_le_mul_of_nonneg_left (e i) ht.1).trans (mul_le_of_le_one_left hD ht.2.le))
    a (mul_nonneg hv hD) (fun i => by
      rw [slide, dist_chord_right, coe_step ⟨ht.1,ht.2.le⟩]
      gcongr; exact e i)

theorem Legal.drain_limit [Finite ι] [Finite κ]
    (hp : Legal P) (a : ι → X) {k : κ → ι} (hk : Function.Injective k) :
    Tendsto (fun t => fee (drain P (range k)ᶜ t) a) atTop (𝓝 (fee (P ∘ k) (a ∘ k))) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let p : X := Classical.ofNonempty
  obtain ⟨D,hD,b⟩ : ∃ D, 0 ≤ D ∧ ∀ i, dist (a i) p ≤ D := by
    obtain ⟨d,hd⟩ := (finite_range (fun i => dist (a i) p)).bddAbove
    exact ⟨_, le_max_left 0 d, fun i => le_max_of_le_right (hd (mem_range_self i))⟩
  obtain ⟨w,hw,h⟩ := hp.buffer
  rw [tendsto_iff_dist_tendsto_zero]
  have u : Tendsto (fun t => D * (Fintype.card ι * (8 * Real.pi * D / (t+w)))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 8 * Real.pi * D) |>.div_atTop
      (tendsto_atTop_add_const_right _ w tendsto_id)).const_mul (Fintype.card ι : ℝ)).const_mul D
  refine squeeze_zero' (.of_forall fun t => dist_nonneg) ?_ u
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [show P ∘ k = drain P (range k)ᶜ t ∘ k by ext; simp [drain]]
  exact rough (hp.drained _ ht) hk
    (fun i hi => (h.width hw i).drained hi ht) (by linarith) hD b

theorem FluxComparison.of_prerequisites : FluxComparison where
  rules {S} _ _ _ _ {ι} _ {P} hp X _ _ _ _ _ _ _ := by
    let := Fintype.ofFinite ι
    exact {
      squeeze := fun hq _ _ hf _ _ hg _ _ hr _ _ he _ hw hw' _ h y => hp.squeeze hq hf hg hr he hw hw' h y le_rfl
      paired := hp.paired
      shrink := fun a => hp.shrink a
      delete := fun a _ _ k hk => le_of_tendsto (hp.drain_limit a hk) (by
        filter_upwards [eventually_ge_atTop 0] with t ht
        rw [drain_eq]
        refine hp.shrink a fun i => ?_
        by_cases h : i ∈ (range k)ᶜ
        · simp only [Pi.smul_apply, indicator_of_mem h, Pi.zero_apply, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos ht (by norm_num)
        · simp only [Pi.smul_apply, indicator_of_notMem h, smul_zero, Pi.zero_apply, le_refl])
      insert := by
        rintro a κ _ k hk s hs w D hw h
        classical
        rw [tsum_fintype]
        have l := hp.drain_limit a hk
        rw [← hs] at l
        exact ge_of_tendsto (l.add_const _) ((eventually_ge_atTop 0).mono
          fun _ ht => hp.drain_change a hw h ht)
    }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
