module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.PrintLaw

import OAI.NumberTheory.Langlands.LatticeModifications.Author.PrintProof
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.AngleClose
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.LinkClosure

/-!
# Closure: Print

-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Author
open DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Custodian

theorem printLaw : PrintLaw := by
  let := DayLaw.proved
  let := BookLaw.proved
  let := sealLaw
  let := Teller.Close.angle
  let := Closure.linkKit
  exact PrintLaw.build

end OAI.NumberTheory.Langlands.LatticeModifications.Author
