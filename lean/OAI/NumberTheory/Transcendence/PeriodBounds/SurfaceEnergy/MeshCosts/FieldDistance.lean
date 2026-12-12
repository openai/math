module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EquivariantFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldDistance

/-!
# Curtain distances

Adapting Heat.Basics, for the arbitrary measure instead of
smooth gown area, and also allowing e.g. disconnected ordinary maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal
open Filter
open scoped Topology ENNReal unitInterval
open Heat (gap gap_self gap_nonneg gap_comm gap_triangle)

variable {S T : Type} {X : Type*} [PseudoMetricSpace X]

section
variable [TopologicalSpace S] [TopologicalSpace T] {p : T → S}
  {ρ : deck p →* (X ≃ᵢ X)} {f h : T → X}

lemma gap_apply (hp : Curtain p) (hf : Equivariant ρ f) (hh : Equivariant ρ h) (x : T) :
    gap p f h (p x) = dist (f x) (h x) := by
  have hx : ∃ y, p y = p x := ⟨_,rfl⟩
  obtain ⟨γ, he⟩ := hp.transitive hx.choose_spec.symm
  rw [gap, dite_eq_left hx, ← he, hf, hh]
  exact (ρ γ).dist_eq _ _

lemma gap_continuous (hp : Curtain p)
    (hf : Equivariant ρ f) (hh : Equivariant ρ h)
    (cf : Continuous f) (ch : Continuous h) :
    Continuous (gap p f h) := by
  rw [(hp.cover.isOpenMap.isQuotientMap hp.cover.continuous hp.surj).continuous_iff]
  simpa only [Function.comp_def, gap_apply hp hf hh] using cf.dist ch
end

variable [MeasurableSpace S] (μ : Measure S)

def d₂ (p : T → S) (f h : T → X) : ℝ := √(∫ x, gap p f h x ^ 2 ∂μ)

lemma d₂_sq (p : T → S) (f h : T → X) :
    d₂ μ p f h ^ 2 = ∫ x, gap p f h x ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma d₂_nonneg (p : T → S) (f h : T → X) : 0 ≤ d₂ μ p f h :=
  Real.sqrt_nonneg _

lemma d₂_comm (p : T → S) (f h : T → X) : d₂ μ p f h = d₂ μ p h f := by
  unfold d₂
  rw [gap_comm]

lemma d₂_self (p : T → S) (f : T → X) : d₂ μ p f f = 0 := by simp [d₂, gap_self]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
