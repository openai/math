module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Static
import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Exhibit.Constant
import OAI.NumberTheory.Langlands.LatticeModifications.Day.FiligreeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LoggiaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Gild.ElevClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open Billet _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

theorem staticReader :
    ∀ᶠ t in daytime, StaticReader t.W t.d t.r t.c := by
  filter_upwards [tradeRow,solarium,port] with t row sol law
  have faculty : Faculty t.W t.d t.r t.c :=
    ⟨sol.treaty,
      fun l g => ⟨(row _ _ g).1.2.2, (row _ _ g).2.2⟩,
      fun a => (law a).ignition.fuel⟩
  constructor
  intro R L m e good b fund
  obtain ⟨stock,parcel⟩ := Exhibit.constant (fun d => Gild.fare (L.g d)) good fund
  refine ⟨stock, fun u ready => Exhibit.issue ready faculty (good.reindex u)
    (fun i => stock (u i)) ?_⟩
  intro v
  obtain ⟨M,count,g,cut,pts⟩ := parcel v
  refine ⟨M,count,fun i => g (u i),fun i => cut (u i),?_⟩
  intro p
  obtain ⟨j,mem,x,pts'⟩ := pts p
  exact ⟨j,mem,x,fun i => pts' (u i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Day
