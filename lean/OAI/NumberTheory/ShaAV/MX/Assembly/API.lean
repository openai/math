module

public import OAI.NumberTheory.ShaAV.MX.Draw

/-!
# Integration interfaces for transfer results
-/

@[expose] public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets.Raw Filter

variable [NNData] [NNTheory] [ArchTorusKit] [PathKit]

class LocalizationKit : Prop where
  loc (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g] :
    ∀ᶠ A in large X, ∀ l (W : Draw A l),
      SolCost W.pack → ∀ᶠ j in atTop, TestLoc j (W.pack j) (1 / 2)

class WalkKit : Prop where
  step (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g] :
    ∀ᶠ A in large X, ∀ l (W : Draw A l),
      SolCost W.pack → SolPath W.pack

class BridgeKit : Prop where
  bridge (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g] (F : Amb) [NumberField F] (hF : X.Defined F) :
    ∀ᶠ A in large X, F ≤ A.K → ∀ l (W : Draw A l),
      SolCost W.pack → SolBridge W.pack

end SAV.MX
