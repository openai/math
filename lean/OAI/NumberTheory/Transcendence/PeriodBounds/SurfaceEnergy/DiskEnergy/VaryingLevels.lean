module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Secants

/-!
# Varying levels

Simultaneous radial derivative from convexity and the one-at-a-time derivative.
Also shrinking, and estimates for insertion in stages.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

section
open Asymptotics

/-- If a function touches a convex graph from above, its derivative
also gives the derivative of the graph. Cf. Bulb's `Soft` criterion. -/
private theorem touches {f g : ℝ → ℝ} {m : ℝ}
    (hmid : ∀ᶠ t in 𝓝 (0:ℝ), 2*f 0 ≤ f t + f (-t))
    (hd : HasDerivAt g m 0) (he : f 0 = g 0) (h : ∀ᶠ t in 𝓝 (0:ℝ), f t ≤ g t) :
    HasDerivAt f m 0 := by
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  have k := h.and (hd.isLittleO.bound hc)
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  filter_upwards [k,neg.eventually k,hmid] with t hf hb hm
  simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_le] at hf hb ⊢
  constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {s : Set E} {u v : E} {m n : ℝ}

theorem convex_deriv_add (hc : ConvexOn ℝ s F) (hs : s ∈ 𝓝 (0 : E))
    (hu : HasDerivAt (fun t : ℝ => F (t • u)) m 0)
    (hv : HasDerivAt (fun t : ℝ => F (t • v)) n 0) :
    HasDerivAt (fun t : ℝ => F (t • (u+v))) (m+n) 0 := by
  have c := fun (x y : E) (hx : x ∈ s) (hy : y ∈ s) =>
    hc.2 hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have near (a : ℝ) (x : E) : ∀ᶠ t in 𝓝 (0:ℝ), (a*t) • x ∈ s :=
    (show Tendsto (fun t => (a*t) • x) (𝓝 0) (𝓝 0) by
      simpa using ((continuous_id'.tendsto (0:ℝ)).const_mul a).smul_const x)
      (eventually_mem_set.mpr hs)
  refine touches (g := fun t => 1/2 * F ((2*t) • u) + 1/2 * F ((2*t) • v)) ?_ ?_ ?_ ?_
  · filter_upwards [near 1 (u+v),near (-1) (u+v)] with t h k
    simp only [one_mul, neg_mul] at h k
    have z := c _ _ h k
    simp only [neg_smul,smul_neg,add_neg_cancel,smul_eq_mul] at z ⊢
    rw [zero_smul]
    linarith
  · refine (((hu.const_mul _).add (hv.const_mul _)).comp_of_eq 0 ((hasDerivAt_id' _).const_mul 2)
      (by simp)).congr_deriv ?_
    ring
  · simp only [mul_zero, zero_smul]
    ring
  · filter_upwards [near 2 u,near 2 v] with t h k
    exact (le_of_eq (congrArg F (by module))).trans (c _ _ h k)

theorem convex_deriv_sum (hc : ConvexOn ℝ s F) (hs : s ∈ 𝓝 (0 : E))
    {ι : Type*} (u : ι → E) {m : ι → ℝ}
    (hu : ∀ i, HasDerivAt (fun t : ℝ => F (t • u i)) (m i) 0)
    (k : Finset ι) :
    HasDerivAt (fun t : ℝ => F (t • ∑ i ∈ k, u i)) (∑ i ∈ k, m i) 0 := by
  classical
  induction k using Finset.induction with
  | empty => simp; exact hasDerivAt_const ..
  | insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact convex_deriv_add hc hs (hu _) ih

end

variable [IsSurface S] [CompactSpace S]
  {ι : Type} [Fintype ι] {P : ι → Port S}
  {X : Type*} [MetricSpace X] [WSpace X] [Space X] [PureSpace X] [Nonempty X]
  {a : ι → X} {f : S → X}

theorem Legal.pump (hp : Legal P) (hf : Filled P a f) (r : ι → ℝ) :
    HasDerivAt (fun t : ℝ => fee (widen P (t • r)) a)
      (∑ i, shellPower (P i) f (a i) * r i) 0 := by
  obtain ⟨d,hd,h⟩ := hp.buffer
  change Legal (widen P (fun _ => d)) at h
  have hs : Iic (fun _ : ι => d) ∈ 𝓝 0 :=
    eventually_all.mpr fun i => ((continuous_apply i).tendsto 0).eventually (ge_mem_nhds hd)
  classical
  nth_rw 1 [← Finset.univ_sum_single r]
  refine convex_deriv_sum ((h.rates X).box_wide a) hs _ (fun i => ?_) _
  simp_rw [← Pi.single_smul,smul_eq_mul,widen_single]
  exact ((hp.rates X).radius i _ hf).comp_of_eq _
    (((hasDerivAt_id' _).mul_const _).congr_deriv (one_mul _)) (zero_mul _).symm

theorem Legal.pump_at (r : ι → ℝ) {x : ℝ} (hp : Legal (widen P (x • r)))
    (hf : Filled (widen P (x • r)) a f) :
    HasDerivAt (fun t : ℝ => fee (widen P (t • r)) a)
      (∑ i, shellPower (widen P (x • r) i) f (a i) * r i) x := by
  have h := hp.pump hf r
  simp only [widen_widen, ← add_smul] at h
  rw [← sub_self x] at h
  simpa using h.comp_sub_const x x

omit [IsSurface S] [CompactSpace S] [WSpace X] [Space X] [PureSpace X] [Nonempty X] in
theorem shellPower_nonneg (p : Port S) (f : S → X) (x : X) :
    0 ≤ shellPower p f x :=
  mul_nonneg Real.pi_pos.le (integral_nonneg fun _ => sq_nonneg _)

theorem Legal.shrink (hp : Legal P) (a : ι → X) {r : ι → ℝ} (hr : r ≤ 0) :
    fee (widen P r) a ≤ fee P a := by
  suffices AntitoneOn (fun t : ℝ => fee (widen P (t • r)) a) (Ici 0) from
    by simpa using this self_mem_Ici (mem_Ici.mpr zero_le_one) zero_le_one
  have h (x : ℝ) (hx : x ∈ Ici 0) : Legal (widen P (x • r)) :=
    hp.widen_down (fun i => mul_nonpos_of_nonneg_of_nonpos hx (hr i))
  choose! f hf using fun x hx => ((h x hx).rates X).solve a
  have d := fun x hx => (h x hx).pump_at r (hf x hx)
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt)
    (fun _ _ => Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (shellPower_nonneg ..) (hr i))

section
variable {s : Set ι} {x : ℝ}

open Classical

omit [IsSurface S] [CompactSpace S] [Fintype ι] in
theorem drain_eq :
    drain P s x = widen P (x • s.indicator (fun _ => -1)) := by
  funext i; by_cases h : i ∈ s <;> simp [h,drain,widen]

omit [IsSurface S] [CompactSpace S] [Fintype ι] in
@[simp] theorem drain_zero : drain P s 0 = P := by rw [drain_eq, zero_smul, widen_zero]

omit [IsSurface S] [CompactSpace S] [Fintype ι] in
theorem drain_disk (hx : 0 ≤ x) (i : ι) : (drain P s x i).disk ⊆ (P i).disk := by
  by_cases h : i ∈ s
  · simpa [h, drain] using (P i).disk_mono (neg_nonpos.mpr hx)
  · simp [h, drain]

omit [IsSurface S] [CompactSpace S] [Fintype ι] in
theorem Legal.drained (hp : Legal P) (s : Set ι) (hx : 0 ≤ x) : Legal (drain P s x) := by
  rw [drain_eq]
  refine hp.widen_down fun i => ?_
  by_cases h : i ∈ s <;> simp [h,hx]

omit [IsSurface S] [CompactSpace S] [Fintype ι] in
theorem Width.drained {i : ι} {w : ℝ} (hw : Width P i w) (hi : i ∈ s) (hx : 0 ≤ x) :
    Width (drain P s x) i (x+w) := by
  have k : (drain P s x i).add (x+w) = (P i).add w := by simp [drain,hi,Port.add_add]
  exact ⟨add_pos_of_nonneg_of_pos hx hw.pos, k.symm ▸ hw.sound,
    fun j h => by rw [k]; exact (hw.clear j h).mono_right (drain_disk hx _)⟩

theorem drain_deriv (hp : Legal P) (hx : 0 ≤ x) (hf : Filled (drain P s x) a f) :
    HasDerivAt (fun t => fee (drain P s t) a)
      (-(∑ i : s, shellPower (drain P s x i) f (a i))) x := by
  have h := hp.drained s hx
  simp_rw [drain_eq] at h hf ⊢
  refine (h.pump_at _ hf).congr_deriv ?_
  let g := fun i => shellPower (widen P (x • s.indicator (fun _ => -1)) i) f (a i)
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ s)) (by simp) g,
      ← Finset.sum_neg_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases k : i ∈ s <;> simp [k,g]

end

variable [MeromorphicJets.ImmersionExistence] [CompleteSpace X] [DiskSpace X]

omit [PureSpace X] [Nonempty X] in
theorem Filled.power_le (hf : Filled P a f) (hp : Legal P)
    {i : ι} {w : ℝ} (hw : Width P i w)
    {D : ℝ} (hm : ∀ z, dist (a i) (f ((P i).read w z)) ≤ D) :
    shellPower (P i) f (a i) ≤ Real.pi * D^2 / w^2 := by
  unfold shellPower
  rw [mul_div_assoc, ← div_pow]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_const ((D/w)^2)) (.of_forall fun z => ?_)) (by simp)
  apply le_of_tendsto (((hf.land hp i).speed_limit z).pow 2)
  filter_upwards [Ioc_mem_nhdsGT hw.pos] with t ht
  refine pow_le_pow_left₀ (div_nonneg dist_nonneg ht.1.le) ((div_le_iff₀ ht.1).mpr ?_) _
  exact (lining_dist hw.pos (lining_const _ _) (hf.lining hw)
    (fun z => (hf.eq i ((P i).read_zero_mem z)).symm) hm ⟨ht.1.le, ht.2⟩ z).trans_eq (by ring)

open Classical in
theorem Legal.drain_change (hp : Legal P) (a : ι → X)
    {s : Set ι} {w D : ι → ℝ} (hw : ∀ i ∈ s, Width P i (w i))
    (h : ∀ h : ℝ, 0 ≤ h → ∃ f, Filled (drain P s h) a f ∧
      ∀ i ∈ s, ∀ z, dist (a i) (f ((P i).read (w i) z)) ≤ D i)
    {t : ℝ} (ht : 0 ≤ t) :
    fee P a ≤ fee (drain P s t) a + ∑ i : s, Real.pi * D i ^ 2 / w i := by
  let N (i : s) := Real.pi * D i ^ 2
  let g (x : ℝ) := ∑ i : s, N i / (x + w i)
  have pos (i : s) {x : ℝ} (hx : 0 ≤ x) := add_pos_of_nonneg_of_pos hx (hw _ i.2).pos
  suffices MonotoneOn (fun x => fee (drain P s x) a - g x) (Ici 0) by
    have k := this self_mem_Ici ht ht
    have : 0 ≤ g t := Finset.sum_nonneg fun i _ => div_nonneg
      (mul_nonneg Real.pi_pos.le (sq_nonneg _)) (pos i ht).le
    simpa [g,N] using sub_le_iff_le_add.mp (k.trans (sub_le_self _ this))
  have gd (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt g (-(∑ i : s, N i / (x + w i)^2)) x := by
    rw [← Finset.sum_neg_distrib]
    unfold g
    apply HasDerivAt.fun_sum
    intro i _
    simpa [neg_div] using
      (hasDerivAt_const x (N i)).fun_div ((hasDerivAt_id' _).add_const _) (pos i hx).ne'
  choose! f hf hm using h
  have d := fun x hx => (drain_deriv hp hx (hf x hx)).sub (gd x hx)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt)
    (fun x hxi => sub_nonneg.mpr (neg_le_neg (Finset.sum_le_sum fun i _ => ?_)))
  have hx := interior_subset hxi
  exact (hf x hx).power_le (hp.drained s hx) ((hw _ i.2).drained i.2 hx)
    (by simpa [drain, i.2, Port.read_add] using hm x hx _ i.2)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
