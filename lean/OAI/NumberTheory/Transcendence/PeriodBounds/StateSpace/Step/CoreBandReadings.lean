module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BandReadings
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreLength

/-!
# Length of a warmed state
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Warming

variable [AmbientSpace.AmbientFacts] [HeatFacts] [WarmBoundLaw]
    [Arena.ReynoldsFact] [UniformLengthLaw]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

omit [AmbientSpace.AmbientFacts] [HeatFacts] [Arena.ReynoldsFact] [UniformLengthLaw] in
lemma localized_warm {R : ℕ} {v : A (innerLabels ι R)} (h : Heats t v) :
    (warm t v).Localized := by
  obtain ⟨a,g⟩ := warm_bounds (ι := ι) t.width
  exact (g le_rfl h).1.localized

lemma length_warm {R : ℕ} {v : A (innerLabels ι R)} (h : Heats t v) :
    (warm t v).length ≤ (AmbientSpace.embed t v).length := by
  obtain ⟨a,g⟩ := warm_bounds (ι := ι) t.width
  obtain ⟨c,d⟩ := g le_rfl h
  refine le_of_tendsto (tendsto_length_of_approx c.localized a
    ((a.ready_eventually _).mono fun _ hn => d hn)) ?_
  filter_upwards [DigitBand.eventually_radial ((Region.dark R).all ι)] with n hn
  have z := DigitBand.radial_zero (ι := ι) n
  rw [← embed_rawOn v hn, AmbientSpace.length_embed z.1 z.2]
  exact sub_le_sub (Arena.length_reynolds _ _) le_rfl

end Warming

theorem WarmLaw.of_prerequisites [AmbientSpace.AmbientFacts] [HeatFacts] [WarmBoundLaw]
    [Arena.ReynoldsFact] [UniformLengthLaw] : WarmLaw where
  localized_warm := Warming.localized_warm
  length_warm := Warming.length_warm

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
