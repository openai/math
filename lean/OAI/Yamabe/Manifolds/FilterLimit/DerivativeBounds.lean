module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace OAI

/-!
# Smooth convergence from derivative bounds

On locally convex sets in finite-dimensional spaces, pointwise convergence plus
locally uniform derivative bounds through order n+1 implies locally uniform convergence
through order n. This file proves it for the joint filters on the product of the parameter
space and the spatial domain.

* `taylor_of_tendsto`: proposed locally uniform limits of derivatives do form a Taylor
  series for the pointwise limit.
* `tendsto_iterated_of_bounded`: when given bounds instead, along ultrafilters get
  locally uniform limits by compactness and equicontinuity; deduce convergence for
  the original filter by uniqueness of derivatives.
-/

public section

open Filter Function Set Topology

namespace Yamabe.Manifolds.FilterLimit

variable {I E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {x : E} {l : Filter I}

/-- Apply the mean-value estimate uniformly in parameters. -/
theorem mvt_eventually
    {f : I → E → F} {D : I → E → E →L[ℝ] F} {L : E →L[ℝ] F} {C : ℝ}
    (hx : x ∈ s) (hc : ∃ t ∈ 𝓝[s] x, t ⊆ s ∧ Convex ℝ t)
    (hd : ∀ᶠ z in l ×ˢ 𝓝[s] x, HasFDerivWithinAt (f z.1) (D z.1 z.2) s z.2)
    (hb : ∀ᶠ z in l ×ˢ 𝓝[s] x, ‖D z.1 z.2 - L‖ ≤ C) :
    ∀ᶠ z in l ×ˢ 𝓝[s] x, ‖f z.1 z.2 - f z.1 x - L (z.2 - x)‖ ≤ C * ‖z.2 - x‖ := by
  obtain ⟨a, ha, u, hu, h⟩ := eventually_prod_iff.mp (hd.and hb)
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhdsWithin_iff.mp hu
  obtain ⟨t, ht, hts, htc⟩ := hc
  let v := Metric.ball x r ∩ t
  have hv : v ∈ 𝓝[s] x := inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)) ht
  have hvc : Convex ℝ v := (convex_ball x r).inter htc
  have hvs : v ⊆ s := inter_subset_right.trans hts
  have hvu : ∀ y ∈ v, u y := fun _ hy => hru ⟨hy.1, hvs hy⟩
  refine eventually_prod_iff.mpr ⟨a, ha, (· ∈ v), hv, fun {i} hi {y} hy => ?_⟩
  exact hvc.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f' := D i)
    (fun z hz => (h hi (hvu z hz)).1.mono hvs)
    (fun z hz => (h hi (hvu z hz)).2)
    (mem_of_mem_nhdsWithin hx hv) hy

/-- Joint convergence of derivatives at one point plus pointwise convergence of functions
nearby yields a derivative of the limit, up to the boundary. -/
theorem hasFDerivWithinAt_of_tendsto [l.NeBot]
    {f : I → E → F} {D : I → E → E →L[ℝ] F}
    {g : E → F} {L : E →L[ℝ] F}
    (hx : x ∈ s) (hc : ∃ t ∈ 𝓝[s] x, t ⊆ s ∧ Convex ℝ t)
    (hd : ∀ᶠ z in l ×ˢ 𝓝[s] x, HasFDerivWithinAt (f z.1) (D z.1 z.2) s z.2)
    (hp : ∀ᶠ y in 𝓝[s] x, Tendsto (fun i => f i y) l (𝓝 (g y)))
    (hD : Tendsto (uncurry D) (l ×ˢ 𝓝[s] x) (𝓝 L)) :
    HasFDerivWithinAt g L s x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hb : ∀ᶠ z in l ×ˢ 𝓝[s] x, ‖D z.1 z.2 - L‖ ≤ ε := by
    simpa only [← dist_eq_norm_sub] using! hD.eventually (Metric.closedBall_mem_nhds L hε)
  obtain ⟨a, ha, u, hu, h⟩ := eventually_prod_iff.mp (mvt_eventually hx hc hd hb)
  have hpx := hp.self_of_nhdsWithin hx
  filter_upwards [hu, hp] with y hy hpy
  exact le_of_tendsto ((hpy.sub hpx).sub_const _).norm (ha.mono fun _ hi => h hi hy)

/-- Local joint bound on derivatives upgrades pointwise convergence to joint. -/
theorem tendsto_prod_of_bounded_deriv
    {f : I → E → F} {D : I → E → E →L[ℝ] F} {g : F} {C : ℝ}
    (hx : x ∈ s) (hc : ∃ t ∈ 𝓝[s] x, t ⊆ s ∧ Convex ℝ t)
    (hd : ∀ᶠ z in l ×ˢ 𝓝[s] x, HasFDerivWithinAt (f z.1) (D z.1 z.2) s z.2)
    (hb : ∀ᶠ z in l ×ˢ 𝓝[s] x, ‖D z.1 z.2‖ ≤ C)
    (hp : Tendsto (fun i => f i x) l (𝓝 g)) :
    Tendsto (uncurry f) (l ×ˢ 𝓝[s] x) (𝓝 g) := by
  have h : ∀ᶠ z in l ×ˢ 𝓝[s] x, ‖f z.1 z.2 - f z.1 x‖ ≤ C * ‖z.2 - x‖ := by
    simpa using mvt_eventually (L := 0) (C := C) hx hc hd (by simpa)
  have hp' : Tendsto (fun z => f z.1 x) (l ×ˢ 𝓝[s] x) (𝓝 g) := hp.comp tendsto_fst
  have hz : Tendsto Prod.snd (l ×ˢ 𝓝[s] x) (𝓝 x) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hz' : Tendsto (fun z => f z.1 z.2 - f z.1 x) (l ×ˢ 𝓝[s] x) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ => norm_nonneg _) h
      (by simpa using (hz.sub_const x).norm.const_mul C)
  simpa using! hz'.add hp'

/-- If a family converges jointly toward a limiting function at each point of a set,
the limiting function is continuous there (regardless of regularity of the family). -/
theorem continuousOn_of_tendsto [l.NeBot]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace Y]
    {s : Set X} {f : I × X → Y} {g : X → Y}
    (h : ∀ x ∈ s, Tendsto f (l ×ˢ 𝓝[s] x) (𝓝 (g x))) : ContinuousOn g s := by
  intro x hx u hu
  obtain ⟨v, hv, hvc, hvu⟩ := exists_mem_nhds_isClosed_subset hu
  obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.mp (h x hx hv)
  change g ⁻¹' u ∈ 𝓝[s] x
  filter_upwards [hb, self_mem_nhdsWithin] with y hyb hys
  have hg : Tendsto (fun i => f (i, y)) l (𝓝 (g y)) :=
    (h y hys).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hys))
  exact hvu (hvc.mem_of_tendsto hg <| mem_of_superset ha fun i hi => hab ⟨hi, hyb⟩)

/-! ### Taylor series -/

variable {n : ℕ∞} {f : I → E → F} {g : E → F}

/-- Joint limits of a family of Taylor series form a Taylor series for the limit. -/
theorem taylor_of_tendsto [l.NeBot]
    {p : I → E → FormalMultilinearSeries ℝ E F} {q : E → FormalMultilinearSeries ℝ E F}
    (hc : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, t ⊆ s ∧ Convex ℝ t)
    (hd : ∀ᶠ i in l, HasFTaylorSeriesUpToOn n (f i) (p i) s)
    (hp : ∀ x ∈ s, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hq : ∀ k : ℕ, ↑k ≤ n → ∀ x ∈ s,
      Tendsto (fun z => p z.1 z.2 k) (l ×ˢ 𝓝[s] x) (𝓝 (q x k))) :
    HasFTaylorSeriesUpToOn n g q s := by
  have hq' (k : ℕ) (hk : ↑k ≤ n) (x) (hx : x ∈ s) :
      Tendsto (fun i => p i x k) l (𝓝 (q x k)) :=
    (hq k hk x hx).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hx))
  constructor
  · intro x hx
    refine tendsto_nhds_unique ?_ (hp x hx)
    apply Tendsto.congr' (hd.mono fun i hi => hi.zero_eq x hx)
    exact ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp
      (hq' 0 (by simp) x hx)
  · intro k hk x hx
    have hk' : (k : ℕ∞) < n := by exact_mod_cast hk
    refine hasFDerivWithinAt_of_tendsto (l := l)
      (f := fun i y => p i y k) (D := fun i y => (p i y (k+1)).curryLeft)
      hx (hc x hx) ?_ ?_ ?_
    · filter_upwards [tendsto_fst.eventually hd, tendsto_snd self_mem_nhdsWithin] with z hz hz'
      exact hz.fderivWithin k hk z.2 hz'
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hq' k hk'.le y hy
    · let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F
      have hk'' : ↑(k+1) ≤ n := (ENat.add_one_le_iff (by simp)).mpr hk'
      exact (e.continuous.tendsto _).comp (hq _ hk'' x hx)
  · intro k hk
    exact continuousOn_of_tendsto (hq k (by exact_mod_cast hk))

/-- Ultrafilter convergence in a proper normed space from an eventual bound. -/
theorem tendsto_limUnder_of_bound
    {G : Type*} [NormedAddCommGroup G] [ProperSpace G] {U : Ultrafilter I} {a : I → G} {C : ℝ}
    (h : ∀ᶠ i in (U : Filter I), ‖a i‖ ≤ C) :
    Tendsto a ↑U (𝓝 (limUnder (U : Filter I) a)) := by
  have hm : Metric.closedBall 0 C ∈ U.map a := by
    change ∀ᶠ i in (U : Filter I), dist (a i) 0 ≤ C
    simpa using h
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall (0 : G) C).ultrafilter_le_nhds' _ hm
  change Tendsto a ↑U (𝓝 y) at hy
  rwa [hy.limUnder_eq]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem finiteDimensional_cmlm (k : ℕ) : FiniteDimensional ℝ (E [×k]→L[ℝ] F) := by
  induction k with
  | zero => exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
  | succ k ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F
    exact e.symm.toLinearEquiv.finiteDimensional

private theorem ultra_tendsto
    {p : I → E → FormalMultilinearSeries ℝ E F}
    (hc : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, t ⊆ s ∧ Convex ℝ t)
    (hd : ∀ᶠ i in l, HasFTaylorSeriesUpToOn (n+1 : ℕ∞) (f i) (p i) s)
    (hb : ∀ k : ℕ, ↑k ≤ n+1 → ∀ x ∈ s,
      ∃ C, ∀ᶠ z in l ×ˢ 𝓝[s] x, ‖p z.1 z.2 k‖ ≤ C)
    (U : Ultrafilter I) (hU : ↑U ≤ l) (k : ℕ) (hk : ↑k ≤ n) (x : E) (hx : x ∈ s) :
    Tendsto (fun z => p z.1 z.2 k) ((U : Filter I) ×ˢ 𝓝[s] x)
      (𝓝 (limUnder (U : Filter I) (fun i => p i x k))) := by
  have hk' : ((k+1 : ℕ) : ℕ∞) ≤ n+1 := by exact_mod_cast (add_le_add_left hk 1)
  have hk'' : (k : ℕ∞) < n+1 := (ENat.add_one_le_iff (by simp)).mp hk'
  obtain ⟨B, hB⟩ := hb k hk''.le x hx
  obtain ⟨C, hC⟩ := hb (k+1) hk' x hx
  apply tendsto_prod_of_bounded_deriv (f := fun i y => p i y k)
    (D := fun i y => (p i y (k+1)).curryLeft) (C := C) hx (hc x hx)
  · filter_upwards [(tendsto_fst.mono_right hU).eventually hd,
      tendsto_snd self_mem_nhdsWithin] with z hz hz'
    exact hz.fderivWithin k (by exact_mod_cast hk'') z.2 hz'
  · simp_rw [ContinuousMultilinearMap.curryLeft_norm]
    exact hC.filter_mono (prod_mono hU le_rfl)
  · have : FiniteDimensional ℝ (E [×k]→L[ℝ] F) := finiteDimensional_cmlm k
    apply tendsto_limUnder_of_bound (C := B)
    exact ((tendsto_id.mono_right hU).prodMk (tendsto_const_nhdsWithin hx)).eventually hB

/-- Smooth convergence through order `n` from pointwise convergence and locally uniform
bounds through order `n+1`. -/
theorem tendsto_iterated_of_bounded [l.NeBot]
    (hu : UniqueDiffOn ℝ s)
    (hc : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, t ⊆ s ∧ Convex ℝ t)
    (hd : ∀ᶠ i in l, ContDiffOn ℝ (n+1 : ℕ∞) (f i) s)
    (hp : ∀ x ∈ s, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hb : ∀ k : ℕ, ↑k ≤ n+1 → ∀ x ∈ s,
      ∃ C, ∀ᶠ z in l ×ˢ 𝓝[s] x, ‖iteratedFDerivWithin ℝ k (f z.1) s z.2‖ ≤ C) :
    ContDiffOn ℝ n g s ∧
      ∀ k : ℕ, ↑k ≤ n → ∀ x ∈ s,
        Tendsto (fun z => iteratedFDerivWithin ℝ k (f z.1) s z.2) (l ×ˢ 𝓝[s] x)
          (𝓝 (iteratedFDerivWithin ℝ k g s x)) := by
  let p (i : I) := ftaylorSeriesWithin ℝ (f i) s
  let q (U : Ultrafilter I) (x : E) : FormalMultilinearSeries ℝ E F :=
    fun k => limUnder (U : Filter I) (fun i => p i x k)
  have htp : ∀ᶠ i in l, HasFTaylorSeriesUpToOn (n+1 : ℕ∞) (f i) (p i) s :=
    hd.mono fun _ hi => hi.ftaylorSeriesWithin hu
  have hlim := ultra_tendsto hc htp hb
  have htq (U : Ultrafilter I) (hU : ↑U ≤ l) : HasFTaylorSeriesUpToOn n g (q U) s := by
    refine taylor_of_tendsto hc ?_ (fun x hx => (hp x hx).mono_left hU) (hlim U hU)
    exact (htp.filter_mono hU).mono fun _ hi => hi.of_le (WithTop.coe_le_coe.mpr le_self_add)
  constructor
  · exact (htq _ (Ultrafilter.of_le l)).contDiffOn
  · intro k hk x hx
    rw [tendsto_iff_ultrafilter]
    intro V hV
    let U := V.map Prod.fst
    have hU : ↑U ≤ l := tendsto_fst.mono_left hV
    have hVU : (V : Filter (I × E)) ≤ (U : Filter I) ×ˢ 𝓝[s] x :=
      le_prod.mpr ⟨le_rfl, tendsto_snd.mono_left hV⟩
    rw [← (htq U hU).eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hu hx]
    exact (hlim U hU k hk x hx).mono_left hVU

end Yamabe.Manifolds.FilterLimit

end

end OAI
