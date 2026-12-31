module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray

import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Cover
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.ReductionClosure

/-!
# Closure for Tray covers

Composition from local proofs and imported closures.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloseBox

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

theorem covers (l : S.Scope p) : Drift.Covers l := by
  let := reductionTheory
  let := haveLocale
  let := haveTrajectory
  exact Drift.covers l S.roofs

end OAI.NumberTheory.Langlands.LatticeModifications.CloseBox
