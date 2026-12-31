module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Kit

import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.KitProof
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.BalanceProof
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.WageClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-!
# Closure: ingredients

-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

theorem kit_closed : Kit := by
  let := Pillar.wageKit
  let := balance
  exact kit

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
