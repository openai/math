module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sparks
public import OAI.NumberTheory.Langlands.LatticeModifications.OZeroRead
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Law

/-!
# Observation earnings in deployment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open _root_.Filter KH Supply Filigree Inspector Observance
open scoped AG.Concrete Concrete

set_option autoImplicit false

theorem reading [DayKit] :
    ∀ᶠ t in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p), Reading (t.W.o p e) l
        (t.c.emblem l) (t.W.sampler p e l) := by
  filter_upwards [ingress] with t law p hp e l
  exact reads_fee (law p hp l) (t.W.member p e).has rfl _ (t.W.reader p e l)

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
