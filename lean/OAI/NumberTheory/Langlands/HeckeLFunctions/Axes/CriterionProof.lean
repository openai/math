module

public import OAI.NumberTheory.Langlands.JetCriterion
import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Colors.Valid.EchoProof
import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Colors.Echo.ColorReduction
import OAI.NumberTheory.Langlands.HorizonProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Realize
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Stable

/-!
# Reduction to mixed probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open FundamentalCurve Shadow Forms Pairing

theorem criterion : Criterion where
  infra a mean s mix := by
    have := s.sylvester
    have := s.law.laws
    obtain ⟨e⟩ := s.colors.echo s.law a.valid a.stable
    have sharp : Sharp _ _ := e.reduction s.colors s.law a.valid a.imprints mix
    refine ⟨⟨s.law, horizon_of_faces a.valid.toValid ?_ s.face, sharp.detection, s.kerSplit,
      s.law.good.splittable (Wires.Frame.rect_of_stable s.stable) s.kerSplit,
      s.heats, s.separates⟩, sharp⟩
    intro U hu hn
    obtain ⟨C,c,h⟩ := mean.mean_bound U hu hn
    exact ⟨C,c,fun x hx => h x fun _ _ => hx.strictAt _⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
