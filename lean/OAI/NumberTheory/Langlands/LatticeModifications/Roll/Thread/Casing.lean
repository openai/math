module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Thread
public import OAI.NumberTheory.Langlands.Ac.CuffPair.Abelian
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneLight

/-!
# Cuffs drawn on a film
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Roll.Thread

open _root_.CategoryTheory DG Probe Filter

variable {G : Graph} {σ : Type} {d : σ → ℕ}
    {K : Ac} [Abel K] {R S : Roll G (Line ℚ d) K} (u : Thread R S)

/-- A cuff on the tests at high degree. -/
def Wrapped {i} (p b : G.edge i i) : Prop :=
  ∀ᶠ t in probeHigh d, Ac.CuffPair (R.stroke p t) (u.app i t) (R.stroke b t)

structure Casing : Prop where
  valid : u.Valid
  high (i) : ∀ᶠ t in probeHigh d, R.live i t
  high' (i) : ∀ᶠ t in probeHigh d, S.live i t
  wrapped (i) : ∃ p b : G.edge i i, u.Wrapped p b

end OAI.NumberTheory.Langlands.LatticeModifications.Roll.Thread
