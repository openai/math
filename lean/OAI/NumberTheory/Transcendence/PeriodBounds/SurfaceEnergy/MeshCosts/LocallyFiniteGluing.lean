module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.EnergyRules
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PastingDensities

/-!
# Local finiteness for paste
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter

variable {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]

lemma deep_paste
    {X : Type*} {ρ : (ℂ → X) → ℂ → ℝ} {p : T → S} {f : T → X}
    (hp : IsLocalHomeomorph p) (hs : Function.Surjective p)
    (hi : ∀ c : Tile T, LocallyIntegrableOn (ρ (f ∘ c)) c.source)
    (hd : (pasteDye ρ f).Deep p) :
    HasPaste ρ p f (paste ρ p f) ∧ IsLocallyFiniteMeasure (paste ρ p f) := by
  have g := (hasPaste_iff_tints.mpr (Dye.tints_measure hp hd)).paste
  refine ⟨g,?_⟩
  -- cf. the area instance in SurfaceMetric.Area
  constructor
  intro x
  obtain ⟨i,hx⟩ := SurfaceMetric.Port.exists_mem hp hs x
  have hz := i.e.map_target hx
  obtain ⟨s,hc,h₀,hsc⟩ := exists_compact_subset i.e.open_source hz
  refine ⟨i.e '' s, ?_, ?_⟩
  · have hm := mem_interior_iff_mem_nhds.mp h₀
    simpa only [i.e.map_nhds_eq hz, i.e.right_inv hx] using (image_mem_map (m := i.e) hm)
  · rw [g.tints.port i hc.measurableSet hsc]
    exact ((hi _).integrableOn_compact_subset (hsc.trans i.sub) hc).lintegral_lt_top

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
