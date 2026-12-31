module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Pages
public import OAI.NumberTheory.Langlands.Panel

/-!
Recover full page law (dual variance) from a panel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

def FlagsAPI : Prop :=
  ∀ {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
    {Ω : Type} [Finite Ω] [Nonempty Ω] {r : ℕ} (n : ℕ) (P : Panel Ω C D),
    P.rate * Real.log r = 1 → ∃ F : Flags Ω r n C D, F.Law

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
