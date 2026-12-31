module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Pass
import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Procure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.FiligreeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LoggiaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Gild.ElevClosure

/-! Reader provision.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open Billet _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

theorem reader :
    ∀ᶠ t in daytime, Reader t.W t.d t.r t.c := by
  filter_upwards [tradeRow,solarium,port] with t row sol law
  have faculty : Faculty t.W t.d t.r t.c :=
    ⟨sol.treaty,
      fun l g => ⟨(row _ _ g).1.2.2, (row _ _ g).2.2⟩,
      fun a => (law a).ignition.fuel⟩
  refine ⟨fun _ ready => ready.sent, ?_⟩
  intro R L ready m e good b fund
  obtain ⟨Y,stock,parcel⟩ := Exhibit.procure (fun d => Gild.fare (L.g d)) good fund
  exact ⟨Y,Exhibit.issue ready faculty good stock parcel⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Day
