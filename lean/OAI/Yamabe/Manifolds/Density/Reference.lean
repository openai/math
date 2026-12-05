module

public import OAI.Yamabe.Manifolds.Density.Jacobian
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Riemannian.Riemannian
import OAI.Yamabe.Manifolds.Riemannian.Exists

namespace OAI

/-! A continuous positive reference density and its volume. -/

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

namespace Density

section
variable {X E Y F : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X 1]
  [TopologicalSpace Y] [Space Y] [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [RegularModel Y 1]
  {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : Density Y n V}
  {s t : Set X} {u : Set Y} {f : X → Y}

lemma RegularOn.pullWithin_subset (h : σ.RegularOn u) (hy : Module.finrank ℝ F = n)
    (hs : UniqueDiffOnLeaves s) (hf : SmoothOn 1 f s) (ht : t ⊆ s) (hm : MapsTo f t u) :
    (σ.pullWithin f s).RegularOn t := by
  refine ⟨fun x hx => (h.equivariant _ (hm hx)).pullWithin s, fun x hx e => ?_⟩
  have hw := (hf x (ht hx)).smoothWithin_diffWithin_tangentBundle (m := 0) (by simp)
    (ht hx) hs (mem_chartSource x) (mem_chartSource (f x))
  let a (y) := (diffWithin f s y).comp (((tangentBundle X).frame x y).toContinuousLinearMap.comp e)
  exact h.continuous_eval hy (a := a) hx ((hf.continuousOn.mono ht) x hx) hm
    ((hw.continuousWithinAt.mono ht).clm_comp (continuousWithinAt_const (b := e)))

lemma RegularOn.pullWithin (h : σ.RegularOn u) (hy : Module.finrank ℝ F = n)
    (hs : UniqueDiffOnLeaves s) (hf : SmoothOn 1 f s) (hm : MapsTo f s u) :
    (σ.pullWithin f s).RegularOn s :=
  h.pullWithin_subset hy hs hf Subset.rfl hm

lemma RegularOn.continuousOn_normed {ρ : Density E n V} {s : Set E} (h : ρ.RegularOn s) (e) :
    ContinuousOn (fun x => ρ x e) s := by
  intro x hx
  have w := h.continuous x hx e
  rw [tangentBundle_self] at w
  exact w

end

universe u v

venues.{u,v} X E (n := 1)

variable {n : ℕ}

local notation:arg "D" n:arg => Fin n → ℝ

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma RegularPositiveOn.reference {d : Density X n ℝ}
    (hd : d.RegularPositiveOn univ) (hn : Module.finrank ℝ E = n) : Reference d :=
  ⟨hd, hn, fun hs hf => hd.toRegularOn.pullWithin hn hs hf (mapsTo_univ ..)
    |>.continuousOn_normed (.id ℝ _)⟩

variable (X)

omit [MeasurableSpace X] [BorelSpace X] in
lemma ref_goodPosOn (n : ℕ) : (referenceDensity X n).RegularPositiveOn univ := by
  obtain ⟨g,hg⟩ := Riemannian.exists_smoothMetric_zero X
  have hd := Riemannian.SmoothMetricOn.density_goodPosOn (show g.SmoothMetricOn 0 univ from fun x _ => hg x) n
  have he := (selectDen X n).property ⟨_, hd.toRegularOn, hd.positiveOn⟩
  exact ⟨he.1, he.2⟩

omit [MeasurableSpace X] [BorelSpace X] in
lemma reference (hn : Module.finrank ℝ E = n) : Reference (referenceDensity X n) :=
  (ref_goodPosOn X n).reference hn

lemma refVolume (hn : Module.finrank ℝ E = n) :
    (referenceDensity X n).IsReferenceMeasure (referenceMeasure X n) :=
  (selectVolume _).property (reference X hn).exists_refVolume

lemma ref_isOpenPosMeasure (hn : Module.finrank ℝ E = n) :
    (referenceMeasure X n).IsOpenPosMeasure :=
  (reference X hn).openPos (refVolume X hn)

lemma ref_isLocallyFiniteMeasure (hn : Module.finrank ℝ E = n) :
    IsLocallyFiniteMeasure (referenceMeasure X n) :=
  (reference X hn).locallyFinite (refVolume X hn)

omit [BorelSpace X] in
lemma volume_referenceDensity (hn : Module.finrank ℝ E = n) :
    (referenceDensity X n).volume = referenceMeasure X n := by
  have hr (x) := (ref_goodPosOn X n).positiveOn.ratio_self hn (mem_univ x)
  rw [volume]
  simp [hr, withDensity_const]

end Density

end Yamabe.Manifolds

end

end

end OAI
