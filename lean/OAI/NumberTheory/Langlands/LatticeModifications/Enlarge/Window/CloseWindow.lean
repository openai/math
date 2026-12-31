module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Window
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Window.FitWindow
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.CloseYield
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Close
import OAI.NumberTheory.Langlands.LatticeModifications.Markhouse.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.StampProof
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Enlarge.Window

open Licence DG Emission Lab FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T) (s : ℕ → ℕ) (π : (I → Supply.Tokens) → Prop)

variable {s π}

attribute [local instance]
  haveCanvasLaw stampLaw paintLaw surfaceLaw DayLaw.proved haveCastLaw

/-- Window availability at any warranted policy. -/
theorem offer {p d} (h : P.x.Age P.U p s d P.F P.m)
    (r : Markhouse.Regalia P s π) :
    Warrants P s π := by
  exact fit h r h.prod.valid h.licence.official (fun a => P.run h r.armed a)

/-- Last policy in particular. -/
theorem offer_last {p d} (h : P.x.Age P.U p s d P.F P.m) :
    Warrants P s (Touchdown.Last d) := by
  exact offer P h (Markhouse.legacy P h).2

/-- Free too. -/
theorem offer_free {p d} (h : P.x.Age P.U p s d P.F P.m) :
    Warrants P s FullTest.free := by
  exact offer P h (regalia_free h (offer_last P h).regalia)

end Enlarge.Window

end OAI.NumberTheory.Langlands.LatticeModifications
