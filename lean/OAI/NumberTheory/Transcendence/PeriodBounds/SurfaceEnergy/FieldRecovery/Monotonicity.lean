module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SymmetricFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.FluxPrecision

/-!
# Nondecrease

Local minimality in the sense of no cost decrease, for a Hölder
field which is a W map on an open set, and changes compactly
supported there (*Arithmetic estimates* §C.9).

We shortcut by estimating fluxes directly. Near each hole with
changing data the sampling solution with initial data shadows
the initial field with high accuracy. The flux there is negligible.
Now use convexity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]

theorem subgradient
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {ι : Type} {P : ι → Port S} (c : Prices P X)
    {a : ι → X} {u : S → X} (hu : Filled P a u) (b : ι → X) :
    fee P a ≤ fee P b + ∑' i, flux u (P i) (a i) (b i) := by
  have h := c.rate_zero.value a b hu
  change HasDerivWithinAt (fun t => fee P (slide a b t)) _ _ _ at h
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at h
  suffices -(∑' i, flux u (P i) (a i) (b i)) ≤ fee P b - fee P a by linarith only [this]
  apply le_of_tendsto h
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  rw [slope_def_field, slide_zero, sub_zero, div_le_iff₀ ht.1]
  have c' := c.convex a b (step t)
  change fee P (slide a b t) ≤ _ at c'
  rw [coe_step (Ioc_subset_Icc_self ht)] at c'
  linarith only [c']

variable [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
  [Water.{u}] [Charge.{u}] [ExistenceOfSamples.{u}]

theorem nondecrease
    {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    (ht : Tame S)
    {f g : S → X} (hf : Hold f) (hg : Hold g) (h : Revision f g) :
    cost f ≤ cost g := by
  obtain ⟨U, K, hu, hk, sub, hw, eq⟩ := h
  obtain ⟨δ, d, near⟩ := hk.exists_cthickening_subset_open hu sub
  have r : 0 < δ / 2 := by positivity
  obtain ⟨D, hd, bound⟩ := bound_pair hf.continuous hg.continuous
  obtain ⟨A, ha, nb⟩ := drips ht.tape
  rw [← add_zero (cost g)]
  apply le_of_tendsto_of_tendsto (drip_tendsto ht hf A)
    ((drip_tendsto ht hg A).add (accent_small ht.tape ha hd))
  filter_upwards [drop_osc ht hf ha 3, dripping_rings.{u} ht.tape ha hd r,
    dripping_size ha r, dripping_loaded] with b osc rings small load
  have price := Charge.for_fee b.legal X
  have w := Water.supply b.legal X
  let u := SurfaceEnergy.fill b.P (sample b.P f)
  have fill : Filled b.P (sample b.P f) u := w.solve _

  have pow := pow_nonneg b.n.pos.le 3
  have wid := widening_pos
  -- Shadowing near K.
  have shadow (i : b.ι) (hi : (b.P i).center ∈ K) (x : S)
      (hx : x ∈ ((b.P i).add widening).disk) :
      dist (sample b.P f i) (u x) ≤ 4 * b.h ^ 3 := by
    have hs : closedBall x (δ / 2) ⊆ U :=
      (closedBall_subset_closedBall' (by linarith only [(b.n.dist_halo i hx).trans small])).trans
        ((closedBall_subset_cthickening hi _).trans near)
    have t : dist (u x) (f x) ≤ 2 * b.h ^ 3 := by
      refine rings fill.continuous.continuousOn hf.continuous.continuousOn
        (fill.weakHarmonic.mono inter_subset_right) (hw.mono (inter_subset_left.trans hs))
        (fun y _ => fill.max b.legal (fun j => (bound _ _).1) y (load y)) ?_
      intro j y _ hy
      rw [fill.eq j hy]
      exact osc j y ((b.P j).disk_subset_add wid.le hy)
    exact (dist_triangle_right _ _ _).trans
      ((add_le_add (osc i x hx) t).trans (by linarith only [pow]))

  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  refine (subgradient price fill _).trans (add_le_add le_rfl ((le_abs_self _).trans ?_))
  rw [← one_mul (b.accent D)]
  refine b.accent_sum fun i => ?_
  rw [one_mul]
  by_cases hi : (b.P i).center ∈ K
  · refine (w.flux_bound fill (b.width i) (fun z => shadow i hi _ ((b.P i).read_mem _ z)) _).trans ?_
    have dist : dist (sample b.P f i) (sample b.P g i) ≤ D := by
      rw [dist_comm]
      exact (bound _ _).2
    gcongr
  · rw [show sample b.P g i = sample b.P f i from eq hi, flux_same, abs_zero]
    positivity

theorem Rest.of_prerequisites [Stock] : Rest.{u} where
  nondecrease := by
    intro S _ _ _ _ Y _ _ _ _ _ _ _ f g hf hg h
    let := reference S
    exact FieldRecovery.nondecrease (tame S) hf hg h

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
