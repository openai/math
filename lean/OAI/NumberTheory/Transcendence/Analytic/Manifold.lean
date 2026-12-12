module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Plots and Mathlib's manifolds

For a plot space with compatible Mathlib atlas (`AtlasOK`):

* The atlas defines a complex manifold in Mathlib's sense, and plots
  make a `CManifold`.
* On such spaces, the two notions of regularity of maps agree:
  `HolAt` iff complex `ContMDiffAt` to order `ω` (analytic);
  `SmoothAt` iff real `ContMDiffAt` to order `∞` on a neighborhood.
* The plot structure is **uniquely** determined by the atlas.
* Any complex manifold in Mathlib's sense (analytic, self-model,
  finite-dimensional) has such plots. Conversely, any pure-dimensional
  `CManifold` has such an atlas. An arbitrary `CManifold` is the disjoint
  union of its open pure-dimensional loci.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

open scoped Manifold

/-- All members of the atlas are charts for the plot structure. -/
def AtlasOK (E : Type*) [TopologicalSpace E] [Plots E]
    (X : Type*) [TopologicalSpace X] [Plots X] [ChartedSpace E X] : Prop :=
  ∀ ⦃e⦄, e ∈ atlas E X → HolOn e e.source ∧ HolOn e.symm e.target

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y]

lemma RegChart.read {k : Reg} {E F : Type*} [TopologicalSpace E] [Plots E]
    [TopologicalSpace F] [Plots F] {f : X → Y} {x}
    (e : Chart X E) (g : Chart Y F) (he : x ∈ e.source) (hg : f x ∈ g.source) :
    RegAt k f x ↔ ContinuousAt f x ∧ RegAt k (g ∘ f ∘ e.symm) (e x) := by
  rw [← Function.comp_assoc,e.symm.regAt_comp_iff (Reg.le_hol k) (e.map_source he),
      e.left_inv he]

  exact ⟨fun h => ⟨h.continuousAt, ((g.regAt hg).mono (Reg.le_hol k)).comp h⟩,
    fun ⟨hc,h⟩ => (g.regAt_postcomp_iff (Reg.le_hol k)
      (hc (g.open_source.mem_nhds hg))).mp h⟩

namespace AtlasOK

section
variable {E : Type*} [TopologicalSpace E] [Plots E] [ChartedSpace E X]
    (h : AtlasOK E X)

def chart (x : X) : Chart X E :=
  ⟨chartAt E x, (h (chart_mem_atlas E x)).1, (h (chart_mem_atlas E x)).2⟩

lemma mem_source (x : X) : x ∈ (h.chart x).source := mem_chart_source E x

include h

lemma transition {e g} (he : e ∈ atlas E X) (hg : g ∈ atlas E X) :
    HolOn (e.symm.trans g) (e.symm.trans g).source := by
  rw [OpenPartialHomeomorph.trans_source]
  exact fun _ hx => ((h hg).1 hx.2).comp ((h he).2 hx.1)

lemma plot_iff {n k} {p : Cn n → X} {t} :
    PlotAt k p t ↔ ContinuousAt p t ∧ PlotAt k (chartAt E (p t) ∘ p) t := by
  rw [← regAt_cn, ← regAt_cn]
  exact (RegChart.refl _ _).read (h.chart _) (mem_univ _) (h.mem_source _)

end

theorem unique {E : Type*} [TopologicalSpace E] [Plots E]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace E Z] {P Q : Plots Z}
    (h : @AtlasOK E _ _ Z _ P _) (g : @AtlasOK E _ _ Z _ Q _) : P = Q := by
  have e : @PlotAt Z _ P = @PlotAt Z _ Q := by
    funext k n p t
    rw [@plot_iff Z _ P _ _ _ _ h,@plot_iff Z _ Q _ _ _ _ g]
  cases P; cases Q; cases e; rfl

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Plots E] [IsHolModel E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [Plots F] [IsHolModel F]
    [ChartedSpace E X] [ChartedSpace F Y] (h : AtlasOK E X) (g : AtlasOK F Y)
    {f : X → Y} {x}

include h

lemma pureDim : PureDim X (Module.finrank ℂ E) :=
  fun x => ((h.chart x).hasDim_iff (h.mem_source x)).mp (pureDim_model E _)

lemma cManifold : CManifold X := h.pureDim.cManifold

lemma isManifold : IsManifold 𝓘(ℂ,E) ω X := by
  have := FiniteDimensional.complete ℂ E
  exact isManifold_of_contDiffOn _ _ _ fun _ _ he hg _ hx =>
    (h.transition he hg hx.1).analyticAt.contDiffAt.contDiffWithinAt

include g

lemma holAt_iff : HolAt f x ↔ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ω f x := by
  have := FiniteDimensional.complete ℂ F
  rw [(h.chart x).read (g.chart _) (h.mem_source x) (g.mem_source _),
    contMDiffAt_iff,modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ]
  exact and_congr_right' ⟨fun hf => hf.analyticAt.contDiffAt,
    fun hf => holAt_of_analyticAt hf.analyticAt⟩

omit g in
lemma isManifold_real : IsManifold 𝓘(ℝ,E) ∞ X := by
  have := FiniteDimensional.trans ℝ ℂ E
  exact isManifold_of_contDiffOn _ _ _ fun _ _ he hg _ hx =>
    (h.transition he hg hx.1).contDiffAt.contDiffWithinAt

lemma smoothAt_iff : SmoothAt f x ↔ ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f y := by
  have := FiniteDimensional.trans ℝ ℂ E
  constructor
  · intro hf
    filter_upwards [hf.eventually] with y hy
    rw [contMDiffAt_iff,modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ]
    rw [(h.chart y).read (g.chart _) (h.mem_source y) (g.mem_source _)] at hy
    exact ⟨hy.1,hy.2.contDiffAt⟩
  · intro hf
    have := h.isManifold_real
    have := g.isManifold_real
    have hc := hf.self_of_nhds.continuousAt
    rw [(h.chart x).read (g.chart _) (h.mem_source x) (g.mem_source _),
      Analytic.smoothAt_iff, ← (h.chart x).map_nhds_eq (h.mem_source x), eventually_map]
    refine ⟨hc,?_⟩
    filter_upwards [hf, (chartAt E x).open_source.eventually_mem (h.mem_source x),
      hc ((chartAt F (f x)).open_source.mem_nhds (g.mem_source _))] with y hy he hg
    change f y ∈ (chartAt F (f x)).source at hg
    rw [contMDiffAt_iff_of_mem_source he hg,
      modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at hy
    exact hy.2

lemma holOn_iff {s : Set X} (hs : IsOpen s) :
    HolOn f s ↔ ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,F) ω f s :=
  ⟨fun hf _ hx => ((h.holAt_iff g).mp (hf hx)).contMDiffWithinAt,
   fun hf _ hx => (h.holAt_iff g).mpr (hf.contMDiffAt (hs.mem_nhds hx))⟩

lemma smoothOn_iff {s : Set X} (hs : IsOpen s) :
    SmoothOn f s ↔ ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f s :=
  ⟨fun hf _ hx => ((h.smoothAt_iff g).mp (hf hx)).self_of_nhds.contMDiffWithinAt,
   fun hf _ hx => (h.smoothAt_iff g).mpr
     ((hs.eventually_mem hx).mono fun _ hy => hf.contMDiffAt (hs.mem_nhds hy))⟩

end
end AtlasOK

/-! ## From manifolds to plots -/

namespace Plots

section

variable (E : Type*) [TopologicalSpace E] [Plots E]
    (Z : Type*) [TopologicalSpace Z] [ChartedSpace E Z]

/-- Plots generated by a Mathlib atlas. -/
@[implicit_reducible] def ofManifold : Plots Z := ofAtlas (fun i : atlas E Z => i.val)

end

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [CompleteSpace E] [Plots E] [IsHolModel E]
    (Z : Type*) [TopologicalSpace Z] [ChartedSpace E Z]
    [IsManifold 𝓘(ℂ,E) ω Z]

lemma atlasOK :
    letI := ofManifold E Z
    AtlasOK E Z := by
  let := ofManifold E Z
  have tr : ∀ i j : atlas E Z, HolOn (j.val ∘ i.val.symm)
      (i.val.target ∩ i.val.symm ⁻¹' j.val.source) := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    have ht := ((contDiffGroupoid ω 𝓘(ℂ,E)).compatible hi hj).1
    let g := i.symm.trans j
    have ht' : ContDiffOn ℂ ω g g.source := by simpa [contDiffPregroupoid,g] using ht
    intro x hx
    have hx' : x ∈ g.source := by rwa [OpenPartialHomeomorph.trans_source]
    exact holAt_of_analyticAt (ht'.contDiffAt (g.open_source.mem_nhds hx')).analyticAt
  intro e he
  let c := chartOfAtlas (fun i : atlas E Z => i.val) tr ⟨e,he⟩
  exact ⟨c.regOn,c.regOn_symm⟩

end Plots

/-! ## From plots to manifolds -/

variable {n : ℕ}

@[implicit_reducible] def PureDim.charted (h : PureDim X n) : ChartedSpace (Cn n) X where
  atlas := range (fun e : Chart X (Cn n) => e.toOpenPartialHomeomorph)
  chartAt x := (h x).choose.toOpenPartialHomeomorph
  mem_chart_source x := (h x).choose_spec
  chart_mem_atlas _ := mem_range_self _

lemma PureDim.atlasOK (h : PureDim X n) :
    letI := h.charted
    AtlasOK (Cn n) X := by
  let := h.charted
  rintro _ ⟨e,rfl⟩
  exact ⟨e.regOn,e.regOn_symm⟩

variable (X)

/-- Open pure-dimensional loci. -/
def pureLocus (n : ℕ) : Opens X :=
  ⟨{x | HasDim x n}, isOpen_iff_mem_nhds.mpr fun _ => HasDim.eventually⟩

lemma pureDim_pureLocus (n : ℕ) : PureDim (pureLocus X n) n :=
  fun x => (hasDim_subtype ((pureLocus X n).isOpen.mem_nhds x.2)).mpr x.2

lemma mem_pureLocus_iff [CManifold X] (x : X) : x ∈ pureLocus X n ↔ cdim x = n := hasDim_iff

end OAI.NumberTheory.Transcendence.Analytic
