module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Rig.Rig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Applause
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.TravelKit.Travel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.StagePass.StageCash
import OAI.NumberTheory.Langlands.LatticeModifications.Day.EncoreDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.TerminalDay

/-!
# Day Applause authorization from encore and terminal service
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day
open ArithmeticShtukas.Choreo ArithmeticShtukas.Mountain _root_.Filter

open scoped AG.Concrete Concrete

public theorem applause [DayKit] [TravelKit] :
    ∀ᶠ t : Day in Day.daytime, ∀ p, t.S.Strong p →
      ∀ e (l : t.S.Scope p)
        (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
      ∀ sx : h.tape.Slot (t.W.fleet p),
        Applause t.d (Crest.rig h).hut sx (Iris.broadcast t.S t.c) := by
  filter_upwards [stagePass, terminalAuth] with t earn pay
  exact fun p hp e l h sx =>
    StagePass.applause (earn p hp e l h sx) (pay p hp e l h)

end OAI.NumberTheory.Langlands.LatticeModifications.Day
