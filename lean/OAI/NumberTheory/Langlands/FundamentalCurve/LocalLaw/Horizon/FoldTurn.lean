module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Struts
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Wave
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Wrist

/-!
# Rigidity from struts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

/-- The strut heat equation construction. -/
def Ignite : Prop :=
  ∀ (P : Factor) (f : ℝ → P.A → ℝ), Orbit P f → Rods f → Nonempty (Struts P.j)

theorem fold_turn (i : Ignite) (w : Fold) (r : AngularReal) : Rigidity := by
  intro P f hf h
  obtain ⟨s⟩ := i P f hf h
  obtain ⟨_,k⟩ := w P.j P.ne_zero s
  exact k.rigid r P

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
