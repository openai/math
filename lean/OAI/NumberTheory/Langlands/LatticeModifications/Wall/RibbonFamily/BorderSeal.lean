module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Border
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CapePair.PairCape
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PorticoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Const

/-!
Uniform border over all badges.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily
open AG AG.Space
open scoped AG.Concrete LatticeModifications.Concrete

variable {R : Roster} (S : Shape R)

set_option backward.isDefEq.respectTransparency.types false in
theorem borders : Borders S := by
  have k : Badge.ConstantJ R := by
    intro A _ _
    exact (J.map_const_bijective R.k).surjective
  have spot {X : Space R.k} (x : X R.home) : Axle.spot x = point x ⊥ := by
    rw [Axle.spot,bpt_comp,ptMap_ofPoint]
    exact congrArg _ (Subsingleton.elim ..)
  have : ChowField R.k := chowField R.k R.p
  filter_upwards [CapePair.banners S k] with l h
  obtain ⟨Z,c,s,e⟩ := h
  refine ⟨Z,c,?_,?_⟩
  · simpa only [spot] using s
  · intro b
    rw [Badge.shade,spot]
    exact e b

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily
