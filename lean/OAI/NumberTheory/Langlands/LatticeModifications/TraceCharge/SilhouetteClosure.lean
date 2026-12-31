module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Silhouette.Rules
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Scene

/-! # Era closure for trace laws -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission _root_.Filter
set_option autoImplicit false

open scoped AG.Concrete LatticeModifications.Concrete

theorem silhouette [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, ∀ [Payroll t.W], Silhouette t.W t.d t.r t.c := by
  filter_upwards [landscape] with t h payroll
  exact h.toSilhouette

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
