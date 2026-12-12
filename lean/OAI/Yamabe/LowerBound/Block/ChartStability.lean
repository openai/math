module

public import OAI.Yamabe.LowerBound.Block.AdaptedCharts
import OAI.Yamabe.MetricCollapse.VerticalCoordinates
import OAI.Yamabe.Surgery.BlockPoint.SmoothStructure

/-!
Local stability of product charts adapted to the collapsing directions of the pants factors.
-/

namespace OAI

namespace Yamabe.LowerBound.Block

open Filter Topology Manifolds Surgery MetricCollapse BlockPoint
open Pants (boundary)
open scoped Yamabe.NormedInstances

variable {ρ d : ℝ}

section Factor
variable {fr : Prop} {V : Submodule ℝ (ℝ × ℝ)} {f : ℝ × ℝ → Pants} {x : ℝ × ℝ}

public theorem AdaptedFactor.localDiffeomorphismAt (h : AdaptedFactor ρ d fr V f x) :
    LocalDiffeomorphismAt ⊤ f x := by
  cases h with
  | collar i hx => exact Pants.cuffL_localDiffeomorphismAt i hx
  | chart hf => exact hf

theorem AdaptedFactor.near {ι : Type} {l : Filter ι} {d' : ι → ℝ}
    {x' : ι → ℝ × ℝ} {fr' : ι → Prop}
    (h : AdaptedFactor ρ d fr V f x)
    (hd : Tendsto d' l (𝓝 d)) (hx : Tendsto x' l (𝓝 x))
    (hfr : fr → ∀ᶠ i in l, fr' i) :
    ∀ᶠ i in l, AdaptedFactor ρ (d' i) (fr' i) V f (x' i) := by
  cases h with
  | collar j hw hr =>
    filter_upwards [hx.fst_nhds.abs.eventually (gt_mem_nhds hw),
      hx.fst_nhds.eventually (gt_mem_nhds hr)]
      with i hw' hr'
    exact .collar j hw' hr'
  | chart hf h =>
    rcases h with h | h
    · have he := (Pants.continuous_boundary.tendsto _).comp (hf.continuousAt.tendsto.comp hx)
      filter_upwards [hx.eventually hf.eventually,
        (tendsto_const_nhds.mul hd).eventually_lt he h]
        with i hf' h'
      exact .chart hf' (.inl h')
    · filter_upwards [hx.eventually hf.eventually, hfr h] with i hf' h'
      exact .chart hf' (.inr h')

-- Instantiate the opening hypothesis on the freeze exception,
-- using continuity of bdry and of the *other* factor.
theorem freeze_near {ι : Type} {l : Filter ι} {d' : ι → ℝ}
    {x' : ι → ℝ × ℝ} {c : Prop} (hf : LocalDiffeomorphismAt ⊤ f x)
    (hd : Tendsto d' l (𝓝 d)) (hx : Tendsto x' l (𝓝 x))
    (h : c ∧ boundary (f x) < d / 8) :
    ∀ᶠ i in l, c ∧ boundary (f (x' i)) < d' i / 8 :=
  .and (.of_forall fun _ => h.1)
    (((Pants.continuous_boundary.tendsto _).comp (hf.continuousAt.tendsto.comp hx)).eventually_lt
      (hd.div_const _) h.2)

end Factor

variable {V : Submodule ℝ CornerCoordinates} {p : CornerCoordinates → BlockPoint} {x : CornerCoordinates}

public theorem AdaptedChart.localDiffeomorphismAt (h : AdaptedChart ρ d V p x) :
    LocalDiffeomorphismAt ⊤ p x := by
  induction h with
  | prod b hf hg => exact (localDiffeomorphismAt_mk _ _).comp (hf.localDiffeomorphismAt.prodMap hg.localDiffeomorphismAt)
  | comp _ hh ih => exact ih.comp hh.localDiffeomorphismAt

theorem AdaptedChart.near {ι : Type} {l : Filter ι} {d' : ι → ℝ}
    {x' : ι → CornerCoordinates} (h : AdaptedChart ρ d V p x)
    (hd : Tendsto d' l (𝓝 d)) (hx : Tendsto x' l (𝓝 x)) :
    ∀ᶠ i in l, AdaptedChart ρ (d' i) V p (x' i) := by
  induction h generalizing x' with
  | prod b hf hg =>
    refine (Eventually.and ?_ ?_).mono fun i hi => .prod b hi.1 hi.2
    · exact hf.near hd hx.fst_nhds (freeze_near hg.localDiffeomorphismAt hd hx.snd_nhds)
    · exact hg.near hd hx.snd_nhds (freeze_near hf.localDiffeomorphismAt hd hx.fst_nhds)
  | comp _ hh ih =>
    filter_upwards [ih (hh.localDiffeomorphismAt.continuousAt.tendsto.comp hx), hx.eventually hh.eventually]
      with i hp' hh'
    exact .comp hp' hh'

public theorem AdaptedChart.eventually (h : AdaptedChart ρ d V p x) :
    ∀ᶠ q : ℝ × CornerCoordinates in 𝓝 (d, x), AdaptedChart ρ q.1 V p q.2 :=
  h.near continuousAt_fst continuousAt_snd

end Yamabe.LowerBound.Block

end OAI
