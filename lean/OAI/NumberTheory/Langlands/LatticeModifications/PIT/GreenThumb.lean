module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Turnip
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

/-! # Cooperation with the clearing test -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory

variable {I : Type} {M : Machine I}

namespace Grove

/-- Horizontal action reads coin insertions. -/
structure Cooperates (G : Grove M) {C : Type*} [Category* C]
    (X : G.graph.Rep C) (T : Turnip M) : Prop where
  unit {a b} (f : G.edge a b) : T.Sown G.hedge f.shoot → IsIso (X.map f)
  agrees {a b} (f g : G.edge a b) :
    T.agrees f.shoot g.shoot → X.map f = X.map g

end Grove

namespace Playbill

variable {D ι : Type} [AddCommGroup D]

/-- Enough for cooperation: test after the stamp, at every live packet. -/
structure GreenThumb (B : Playbill M D ι) (T : Turnip M) : Prop where
  unit {a b} (f : B.grove.edge a b) : T.Sown B.grove.hedge f.shoot →
    ∀ d p, B.roll.live (a,d) p → B.roll.live (b,d) p →
      IsIso (B.roll.stroke (.horizontal f d) p)
  agrees {a b} (f g : B.grove.edge a b) : T.agrees f.shoot g.shoot →
    ∀ d p, B.roll.live (a,d) p → B.roll.live (b,d) p →
      B.roll.stroke (.horizontal f d) p = B.roll.stroke (.horizontal g d) p

end Playbill
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
