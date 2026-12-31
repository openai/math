module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Hush.Sage
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.SageProof
import OAI.NumberTheory.Langlands.LatticeModifications.Day.FortDay
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.LegacyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.AngleClose

/-!
# Daytime silence
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open _root_.Filter
open scoped AG.Concrete Concrete

theorem hush [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, Hush t.W t.d t.r := by
  let := Palm.legacyLaw
  let := XP.haveService
  let := Lab.BookLaw.proved
  let := Teller.Close.angle
  filter_upwards [Day.port, weather, Day.fortLicense, Day.fortified] with t port both lic ft
  let := both.1
  exact hush_of port
    (fun d => (lic d.p d.strong d.e d.l _).box)
    (fun d => ft d.p d.strong d.e d.l _)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
