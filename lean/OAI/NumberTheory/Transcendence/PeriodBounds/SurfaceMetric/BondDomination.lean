module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepthBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy

/-!
# Lip and tension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
  {X : Type*} [PseudoMetricSpace X]

theorem lip_iff_lipAt (g : ConformalMetric S) {f : S → X} :
    SurfaceEnergy.Lip f ↔ ∀ x, ∃ K, g.LipAt f x K := by
  constructor
  · intro h x
    obtain ⟨c,hc,rfl⟩ := Tile.exists_center x
    obtain ⟨C,s,hs,hh⟩ := h c hc
    rw [c.open_source.nhdsWithin_eq hc] at hs
    exact ⟨C / g.stretch c 0, by
      rw [g.lipAt_iff c hc, div_mul_cancel₀ _ (g.pos c hc).ne']
      exact pitch_of_lipschitzOnWith hh hs⟩
  · intro h c z hz
    obtain ⟨_, hk⟩ := h (c z)
    rw [c.open_source.nhdsWithin_eq hz]
    exact (hk.pitch_tile c hz).exists_lip

variable {p : T → S} {f : T → X}

theorem lip_iff_tension (g : ConformalMetric S) (hp : Hol p) (he : IsLocalHomeomorph p) :
    SurfaceEnergy.Lip f ↔ ∀ x, ∃ K, g.BondDomination p f x K := by
  simp_rw [(g.pullback_pull p hp he).tension hp he]
  exact lip_iff_lipAt _

variable {ρ : deck p →* (X ≃ᵢ X)} {g : ConformalMetric S}

theorem Admissible.lip (h : Admissible g ρ f) (hc : Coast g p) :
    SurfaceEnergy.Lip f :=
  (lip_iff_tension g hc.hol hc.reg.cover.isLocalHomeomorph).mpr h.tension

/-- Compact setting compatibility. -/
theorem admissible_compact [CompactSpace S] (hp : Reg p) (hp' : Hol p) :
    Admissible g ρ f ↔ Equivariant ρ f ∧ SurfaceEnergy.Lip f := by
  rw [lip_iff_tension g hp' hp.cover.isLocalHomeomorph]
  exact ⟨fun h => ⟨h.eqv, h.tension⟩, fun h => .of_tension hp h.1 h.2⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
