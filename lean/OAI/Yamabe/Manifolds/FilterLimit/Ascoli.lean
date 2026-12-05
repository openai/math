module

public import OAI.Yamabe.Manifolds.FilterLimit.Space
public import OAI.Yamabe.Manifolds.FilterLimit.DerivativeBounds
import OAI.Yamabe.Manifolds.SpaceParameters

namespace OAI

/-!
# Smooth convergence from derivative bounds

In finite dimension, pointwise convergence with locally uniform bounds through
order `n + 1` gives convergence through order `n`.
-/

public section

open Filter Function Set Topology
namespace Yamabe.Manifolds.FilterLimit

variable {I E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {l : Filter I} [l.NeBot] {n : ℕ∞} {f : FilterLimit l × E → F} {s : Set E}

/-- Common step for interior and corner: the slices are smoothly parametrized
up to the boundary. -/
theorem eventually_contDiff_of_bounded
    (hu : UniqueDiffOn ℝ s)
    (hc : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, t ⊆ s ∧ Convex ℝ t)
    (hd : ∀ᶠ i in l, ContDiffOn ℝ (n+1 : ℕ∞) (fun x => f (.at i, x)) s)
    (hlim : ∀ x ∈ s, Tendsto (fun i => f (.at i, x)) l (𝓝 (f (.limitPoint, x))))
    (hb : ∀ k : ℕ, ↑k ≤ n+1 → ∀ x ∈ s, ∃ C, ∀ᶠ z in l ×ˢ 𝓝[s] x,
      ‖iteratedFDerivWithin ℝ k (fun y => f (.at z.1, y)) s z.2‖ ≤ C) :
    ∀ᶠ p in 𝓝 .limitPoint,
      ContDiffOn ℝ n (fun x => f (p, x)) s ∧ ∀ k : ℕ, ↑k ≤ n → ∀ x ∈ s,
        ContinuousWithinAt
          (fun z => iteratedFDerivWithin ℝ k (fun y => f (z.1, y)) s z.2)
          (univ ×ˢ s) (p, x) := by
  obtain ⟨hd₀, h⟩ := tendsto_iterated_of_bounded hu hc hd hlim hb
  rw [eventually_limitPoint]
  constructor
  · refine ⟨hd₀, fun k hk x hx => continuousWithinAt_limitPoint_prod.mpr ⟨?_, h k hk x hx⟩⟩
    exact (hd₀.ftaylorSeriesWithin hu).cont k (by exact_mod_cast hk) x hx
  · filter_upwards [hd] with i hi
    have hi' := hi.of_le (WithTop.coe_le_coe.mpr le_self_add)
    refine ⟨hi', fun k hk x hx => continuousWithinAt_at_prod.mpr ?_⟩
    exact (hi'.ftaylorSeriesWithin hu).cont k (by exact_mod_cast hk) x hx

theorem smoothAt_of_bounded_local
    (hs : IsOpen s)
    (hd : ∀ᶠ i in l, ContDiffOn ℝ (n+1 : ℕ∞) (fun x => f (.at i, x)) s)
    (hlim : ∀ x ∈ s, Tendsto (fun i => f (.at i, x)) l (𝓝 (f (.limitPoint, x))))
    (hb : ∀ k : ℕ, ↑k ≤ n+1 → ∀ x ∈ s, ∃ C, ∀ᶠ z in l ×ˢ 𝓝 x,
      ‖iteratedFDeriv ℝ k (fun y => f (.at z.1, y)) z.2‖ ≤ C)
    {x : E} (hx : x ∈ s) :
    SmoothAt n f (.limitPoint, x) := by
  have hc : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, t ⊆ s ∧ Convex ℝ t := by
    intro x hx
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hs x hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr), hrs, convex_ball x r⟩
  have hb' : ∀ k : ℕ, ↑k ≤ n+1 → ∀ x ∈ s, ∃ C, ∀ᶠ z in l ×ˢ 𝓝[s] x,
      ‖iteratedFDerivWithin ℝ k (fun y => f (.at z.1, y)) s z.2‖ ≤ C := by
    intro k hk x hx
    obtain ⟨C, hC⟩ := hb k hk x hx
    refine ⟨C, ?_⟩
    rw [hs.nhdsWithin_eq hx]
    filter_upwards [hC, tendsto_snd (hs.mem_nhds hx)] with z hz hz'
    rwa [iteratedFDerivWithin_of_isOpen k hs hz']
  have h := eventually_contDiff_of_bounded hs.uniqueDiffOn hc hd hlim hb'
  apply smoothAt_param_iff.mpr
  change Parametric n (fun (p : FilterLimit l) y => f (p, y)) .limitPoint x
  rw [Parametric, nhds_prod_eq]
  filter_upwards [tendsto_fst.eventually h, tendsto_snd (hs.mem_nhds hx)] with z hz hz'
  refine ⟨(hz.1 z.2 hz').contDiffAt (hs.mem_nhds hz'), fun k hk => ?_⟩
  have hzn : univ ×ˢ s ∈ 𝓝 z := (isOpen_univ.prod hs).mem_nhds ⟨trivial, hz'⟩
  apply ((hz.2 k hk z.2 hz').continuousAt hzn).congr
  filter_upwards [hzn] with w hw
  exact iteratedFDerivWithin_of_isOpen k hs hw.2

theorem smoothAt_of_bounded
    (hs : IsOpen s)
    (hd : ∀ᶠ i in l, ContDiffOn ℝ (n+1 : ℕ∞) (fun x => f (.at i, x)) s)
    (hlim : ∀ x ∈ s, Tendsto (fun i => f (.at i, x)) l (𝓝 (f (.limitPoint, x))))
    (hb : ∀ k : ℕ, ↑k ≤ n+1 → ∃ C, ∀ᶠ i in l, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ k (fun y => f (.at i, y)) x‖ ≤ C)
    {x : E} (hx : x ∈ s) :
    SmoothAt n f (.limitPoint, x) := by
  refine smoothAt_of_bounded_local hs hd hlim ?_ hx
  intro k hk x hx
  obtain ⟨C, hC⟩ := hb k hk
  refine ⟨C, ?_⟩
  filter_upwards [tendsto_fst.eventually hC, tendsto_snd (hs.mem_nhds hx)] with z hz hz'
  exact hz z.2 hz'

end Yamabe.Manifolds.FilterLimit

end

end OAI
