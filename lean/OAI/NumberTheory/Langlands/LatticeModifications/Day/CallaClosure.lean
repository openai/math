module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Milk
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LoggiaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Reap
import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Nest.Ray

/-!
# Daytime harvest
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

theorem milk [DayKit] :
    ∀ᶠ t in daytime, ∀ A : Solo.Donor t.W, Calla.Milk A.out A.l t.d t.r := by
  have widen : Calla.Widen := by
    intro I U A z f x nest core ne sub sx gt
    obtain ⟨C,le,h,w,n,v,u⟩ := nest.extend (nest.hot core ne) sub x gt sx
    exact ⟨C,le,h,w,n,v,n.onFace h.subset,u⟩
  filter_upwards [solarium, port] with t s p A
  have good := t.W.good_o _ A.e A.strong A.l
  intro _ _ _ _ _ _ _ _ _ _ _ gate nurse
  exact Calla.reap widen (s.bright good) (p A).ignition.fuel gate nurse

end OAI.NumberTheory.Langlands.LatticeModifications.Day
