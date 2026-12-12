module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.MarkedEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceQuotients
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.LipschitzFields

/-!
# Convexity transfer with marks

Use Cargo and the ordinary divided convexity result.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

universe u

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  {q : U → S} {ρ : deck q →* (X ≃ᵢ X)}

theorem Redeems.ofCargo (g : TrivializationCostLaw ρ)
    (h : ∃ r : Roof q, r.ψ.ker ≤ ρ.ker) : Redeems ρ := by
  have agrees {f} (hf : Equivariant ρ f) {v : GeometricSystem ρ} {F} (hv : v.Carries f F) :
      bounty ρ f = v.toll F :=
    le_antisymm
      (iSup_le fun _ => iSup_le fun _ => iSup_le fun h => (g.independent hf h hv).le)
      (le_iSup_of_le v (le_iSup_of_le F (le_iSup_of_le hv le_rfl)))
  refine ⟨h, agrees, ?_, ?_⟩
  · rintro f hf ⟨_, _, hv⟩ r hr
    obtain ⟨F, hh, eq, -⟩ := g.roof hf hv r hr
    exact ⟨F, hh, eq⟩
  · intro f hf r hr F hh eq
    obtain ⟨_, _, hv, e⟩ := g.of_roof r hf hr hh eq
    exact ⟨⟨_, _, hv⟩, (agrees hf hv).trans e⟩

variable [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]

-- Appeal to convexity itself to get Hölder interpolants up on the cap.
theorem Redeems.convex [ClosedConvexity.{u}] (hrd : Redeems ρ) :
    HasConvexity (fun f => Equivariant ρ f ∧ Eligible ρ f) (bounty ρ) := by
  intro f k hf hk
  obtain ⟨r, hr⟩ := hrd.small
  obtain ⟨F, ff, ef⟩ := hrd.fills hf.1 hf.2 r hr
  obtain ⟨K, kk, ek⟩ := hrd.fills hk.1 hk.2 r hr
  obtain ⟨good, curve⟩ :=
    (ClosedConvexity.both.2 (Nat.card (deck r.b)) Nat.card_pos).convex F K ff kk
  have h := chordEquivariant hf.1 hk.1
  have p t := hrd.pays (h t) r hr (good t) (fun x => by rw [ef, ek])
  exact ⟨fun t => ⟨h t, (p t).1⟩, (funext (fun t => (p t).2)).symm ▸ curve⟩

end

theorem MarkedEnergy.of_prerequisites [Cargo.{u}] [Hoist] [ClosedConvexity.{u}] : MarkedEnergy.{u} where
  pull hj := by
    have := hj.isEmbedding.t2Space
    have := hj.isEmbedding.secondCountableTopology
    exact QuotientCharts.ascend hj.isLocalHomeomorph
  connected hj hm := (FiniteSurfaceMaps.removal hj.isInducing hm.countable).2.mpr inferInstance
  -- Arithmetic as in CoverCosts.Cove.
  compare h k := by
    refine ⟨h.finite, k.finite, ?_, ?_, ?_, fun e q =>
      (ENNReal.toReal_eq_toReal_iff' h.finite k.finite).mp (by rw [h.identity, k.identity, e, q])⟩
    all_goals rw [h.identity, k.identity]; rintro rfl; ring
  both c h := by
    have redeem := Redeems.ofCargo (Cargo.law h.reg h.hol ⟨c⟩ h.w h.fin)
      (Hoist.small_roof h.reg h.hol ⟨c⟩ _ h.index)
    exact ⟨redeem, redeem.convex⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
