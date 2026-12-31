module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Layer
public import OAI.NumberTheory.Langlands.Panel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

/-- Erase horizontal positions. -/
def Averaging : Prop :=
  ∀ {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
    {V A G Y Ω : Type} [Fintype V] [Fintype A]
    {B : Diagram C V (Option A) G}
    {W : World V (Option A) G} {s : V → Site A Y} {rd c : ℝ}
    (F : Layer B Y) (P : Panel Ω C D), F.Law W s rd c →
    ∃ (C' D' : Ac.{0}) (_ : Abel C') (_ : Measured C') (_ : Abel D') (_ : Measured D')
      (B' : Ground C' V A Y) (P' : Panel Ω C' D'), B'.Law s rd c ∧ P'.rate = P.rate

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
