module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs
public import OAI.NumberTheory.Langlands.FiniteOffOne

/-!
# Sending the wave to a level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open _root_.MeasureTheory

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]
    {G : Type*} [Group G] [TopologicalSpace G]

/-- Distribution at a level (for a Lie quotient, use `LOn q.proj`). -/
def LOn (p : K →ₜ* G) (f : TimeGroup G → ℂ) : ℂ :=
  L K (f ∘ TimeGroup.map p)

/-- Measure at a level, off the identity. -/
def omegaOn [MeasurableSpace G] (p : K →ₜ* G) : Measure (TimeGroup G) :=
  mapOffOne (TimeGroup.map p) (omega K)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
