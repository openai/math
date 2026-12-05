module

public import OAI.Yamabe.Manifolds.Stokes.CylinderDerivative
import OAI.Yamabe.Manifolds.Density.Reference
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

namespace OAI

/-! # Integrating the time derivative -/

public section
noncomputable section

set_option maxSynthPendingDepth 8

open Set Filter Topology Function MeasureTheory
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Stokes
open Bundle

universe u v
venues.{u, v} Y F

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  {p : Orientation Y} {ω : Form (ℝ × Y) V n} {s : Set ℝ}

-- Slice integrand against a fixed measure.
private abbrev coeff (p : Orientation Y) (ω : Form (ℝ × Y) V n) (t : ℝ) (y : Y) :=
  (p.density (part ω t)).ratio (Density.referenceDensity Y n) y

omit [MeasurableSpace Y] [BorelSpace Y] in
private lemma coeff_cont (hy : Module.finrank ℝ F = n) (hp : p.Regular)
    (h : (forms 1 n).SmoothSectionOn 0 ω (slab s)) :
    ContinuousOn (uncurry (coeff p ω)) (slab s) := by
  intro z hz
  let d := Density.referenceDensity Y n
  have hd : d.RegularPositiveOn univ := Density.ref_goodPosOn Y n
  let e₀ := Density.someFrame F n
  let L (y : Y) := (tangentBundle Y).frame z.2 y
  let e (w : ℝ × Y) := (L w.2).toContinuousLinearMap ∘L e₀
  have he w : Bijective (e w) := (L w.2).bijective.comp (Density.someFrame_bijective hy)
  have hc : ContinuousWithinAt (fun w => (d w.2 (e w))⁻¹) (slab s) z :=
    ((hd.continuous z.2 (mem_univ _) e₀).comp continuousWithinAt_snd
      (mapsTo_univ _ _)).inv₀ (hd.positiveOn _ (mem_univ _) _ (he z)).ne'
  let col : Fin n → ℝ × F := fun i => (0, Density.col e₀ i)
  have hc' : ContinuousWithinAt (fun w => (p z.2).sgn e₀ • ω.toContinuousMap z w col) (slab s) z :=
    continuousWithinAt_const.smul
      ((smoothSectionWithin_forms_one_iff.mp (h z hz)).continuousWithinAt.eval_const col)
  refine (hc.smul hc').congr_of_eventuallyEq_of_mem ?_ hz
  have hf := Orientation.regularWithin_iff_frame.mp (hp z.2 (mem_univ _))
  rw [nhdsWithin_univ] at hf
  filter_upwards [continuousWithinAt_snd.eventually hf,
    mem_nhdsWithin_of_mem_nhds (chartSource_mem z)] with w hf hw
  have pos : Fredholm.LinearOrientation.Pos (p z.2) (p w.2) (L w.2).toContinuousLinearMap :=
    ⟨(L w.2).bijective, hf⟩
  unfold uncurry coeff
  rw [(p.equivAt_density _ _).ratio_eq (hd.equivariant _ (mem_univ _)) (he w)]
  change _ = (d w.2 (e w))⁻¹ • ((p z.2).sgn e₀ • ω.toContinuousMap z w col)
  unfold Orientation.density e Form.toContinuousMap
  rw [pos.sgn_comp, part_eq, tangentBundle_frame_prod hw, tangentBundle_self]
  rfl

omit [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
private lemma coeff_deriv (p : Orientation Y)
    (h : (forms 1 n).SmoothSectionOn 1 ω (slab s)) (hs : UniqueDiffOnLeaves s) {t : ℝ} (ht : t ∈ s) (y : Y) :
    HasDerivWithinAt (fun a => coeff p ω a y)
      (coeff p (rate ω (slab s)) t y) s t := by
  let col : Fin n → ℝ × F := fun i => (0, Density.col (Density.someFrame F n) i)
  let L : Alternating (ℝ × F) V n →L[ℝ] V :=
    { toFun := fun α => α col
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      cont := continuous_id.eval_const col }
  simp only [coeff, Density.ratio, Orientation.density, part_eq]
  exact ((L.hasFDerivAt.comp_hasDerivWithinAt t (rate_deriv h hs ht y)).const_smul
    ((p y).sgn (Density.someFrame F n))).const_smul (Density.referenceDensity Y n y (Density.someFrame F n))⁻¹

variable [CompactSpace Y] [Boundaryless Y] [CompleteSpace V] {a b : ℝ}

lemma integral_contraction (hy : Module.finrank ℝ F = n) (hp : p.Regular) (hab : a < b)
    (h : (forms 1 n).SmoothSectionOn 1 ω (slab (Icc a b))) :
    ∫ t in Icc a b, p.integralForm univ (part (contract (exteriorDerivativeWithin ω (slab (Icc a b)))) t) =
      p.integralForm univ (part ω b) - p.integralForm univ (part ω a) := by
  have hs : UniqueDiffOnLeaves (Icc a b) := uniqueDiffOnLeaves_of_uniqueDiffOn (uniqueDiffOn_Icc hab)
  have hs' : UniqueDiffOnLeaves (slab (Y := Y) (Icc a b)) := hs.prod uniqueDiffOnLeaves_univ
  rw [← setIntegral_congr_fun measurableSet_Icc
    (fun _ ht => int_part_rate hy hp hs' h ht)]
  let μ := Density.referenceMeasure Y n
  have : IsLocallyFiniteMeasure μ := Density.ref_isLocallyFiniteMeasure Y hy
  let F₀ := coeff p ω
  let F₁ := coeff p (rate ω (slab (Icc a b)))
  have hc : ContinuousOn (uncurry F₁) (slab (Icc a b)) :=
    coeff_cont hy hp (rate_reg h hs')
  have hi {t} (ht : t ∈ Icc a b) : IntegrableOn (F₀ t) univ μ :=
    hp.integrableForm_of_compactSpace hy (part_reg (h.of_le (by decide)) ht)
  have hi' : Integrable (uncurry F₁) ((volume.restrict (Icc a b)).prod (μ.restrict univ)) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  change (∫ t in Icc a b, ∫ y in univ, F₁ t y ∂μ) =
    (∫ y in univ, F₀ b y ∂μ) - ∫ y in univ, F₀ a y ∂μ
  rw [integral_integral_swap hi', ← integral_sub (hi (right_mem_Icc.mpr hab.le))
    (hi (left_mem_Icc.mpr hab.le))]
  apply setIntegral_congr_fun MeasurableSet.univ
  intro y _
  have hd {t} (ht : t ∈ Icc a b) : HasDerivWithinAt (fun r => F₀ r y) (F₁ t y) (Icc a b) t :=
    coeff_deriv p h hs ht y
  have cont : ContinuousOn (fun t => F₁ t y) (Icc a b) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, trivial⟩)
  beta_reduce
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => F₀ t y) hab.le
    (fun _ ht => (hd ht).continuousWithinAt)
    (fun _ ht => (hd ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (cont.intervalIntegrable_of_Icc hab.le)

end Yamabe.Manifolds.Stokes

end

end

end OAI
