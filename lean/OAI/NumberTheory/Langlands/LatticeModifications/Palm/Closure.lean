module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Law

import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.ChimeProof
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePush
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SunnyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.CloseSpark
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.AngleClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BillingClose
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.LegacyClosure

/-!
# Pawn score law
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

theorem haveLaw : Law := by
  have := Price.InitialAPI.proved
  have := BUP.Law.proved
  have := Lab.BookLaw.proved
  have := DG.roofLaw
  have := sealLaw
  have := havePushLaw
  have := PIT.GlimmerAPI.proved
  have := PIT.ReliefAPI.byGlimmer
  have := haveCanvasLaw
  have := haveCastLaw
  have := Teller.haveSparkLaw
  have := Teller.Close.angle
  have := Teller.Close.billing
  have := Teller.Close.deposit
  have := XP.haveService
  have := legacyLaw
  have := chimeLaw
  exact law

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
