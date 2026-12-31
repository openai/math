module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Observance.Glimmer
import OAI.NumberTheory.Langlands.LatticeModifications.Day.TangentClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Observance.GlimmerProof

/-! # Activation of the vertical epoch-limit calculation -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

theorem glimmer [DayKit] :
    ∀ᶠ t in daytime, ∀ (o : Outpost t.W.bg) (l : t.S.Scope o.p),
      t.W.good o l → Observance.Glimmer o l t.d t.r t.c := by
  filter_upwards [tangent] with t h o l g
  exact Observance.makeGlimmer (h o l g)

end OAI.NumberTheory.Langlands.LatticeModifications.Day
