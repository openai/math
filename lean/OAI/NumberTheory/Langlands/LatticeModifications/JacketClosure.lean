module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrateJacket
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Pages
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Spray
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.CloseCol

/-! # Jacket Kit closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticShtukas

theorem jacketKit : JacketKit := by
  let := Supply.colKit
  exact Yard.Palettes.don {
    cols n v := Supply.ColKit.col_valid n v.book v.rotor.strong.toValid
    split n v _ h := Yard.col_split n v.quotient h
    sends n v := Yard.sends n v.quotient }

end OAI.NumberTheory.Langlands.LatticeModifications
