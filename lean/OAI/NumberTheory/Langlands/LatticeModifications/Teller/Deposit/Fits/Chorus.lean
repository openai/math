module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Rhythm
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
import OAI.NumberTheory.Langlands.LatticeModifications.TorsionStep
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BackbeatClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.LoopClosure

/-!
# Torsion hedge closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  Teller.Close.backbeat Teller.Close.deposit DayLaw.proved
  haveCanvasLaw haveCastLaw Flight.OrbitAPI.proved

open Supply Emission Wall

namespace Teller.Deposit

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {w : x.Wide}
    {P : Counter S F} {D : Deposit (m.station U F) (x.wide w m) P}
    {b : x.Buttons} {j : ℕ → ℕ}

theorem Fits.bareTiny (h : D.Fits b j) (c) :
    (x.scene U F m).Tiny c := by
  exact h.sparse c

theorem Fits.rhythm (h : D.Fits b j) : D.Rhythm := by
  obtain ⟨p,q⟩ := h.backbeat
  exact h.chorus (fun a b _ l k => p a b l l k (.inl rfl))
    (fun a b _ l k => q a b l l k (.inl rfl))

end Teller.Deposit
end OAI.NumberTheory.Langlands.LatticeModifications
