module
public import OAI.NumberTheory.Langlands.LatticeModifications.Locker.Armoire
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure

import OAI.NumberTheory.Langlands.LatticeModifications.Closure.MenuClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Locker.Elbow
import OAI.NumberTheory.Langlands.LatticeModifications.Gild.ElevClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.PlumeClosure

/-!
# Armoire closure at scope
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall
open scoped Concrete AG.Concrete

variable [HaveLocale]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  [MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]

theorem armoire (por : (l.setting Unit).Portrait)
    {r} (w : Reservoir.wellspring.Fits r)
    (g : Rise l Unit) (o : g.Ordinary) :
    Locker.Armoire g r := by
  refine ⟨festive _ (g.rankOne _) w, menu g o por, fun c => ?_⟩
  obtain ⟨k, ready, blue, tip⟩ := chest _ (g.rankOne _) c w
  obtain ⟨Y, valid⟩ := Locker.plain_of_fare (Gild.fare g) o k ready tip
  exact ⟨k,Y,valid,blue⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
