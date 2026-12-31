module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-!
# Lifting comparisons
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance

open Lab

lemma Interval.hears_lift {m : Interval} {P Q : Desk} (f : P.Hom Q)
    {s t} (h : m.hears P s t) : m.hears Q (f.script s) (f.script t) := by
  cases m with
  | equal => exact f.agree h
  | scale q => exact f.blend h
  | wall => exact f.cong h

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
