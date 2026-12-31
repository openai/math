module
import OAI.NumberTheory.Langlands.AG.RatFin

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canopy
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space Filter Set

variable {R : Roster}

/-- Uniform low dimension for canopies. -/
public lemma eventually_canopy_eye (S : Shape R) [ChartDimAPI R.k] [S.OrbitLaw] [S.BedAPI] :
    ∀ᶠ l : ℕ in atTop, ∀ b, (S.gd l).Eye (S.overhead l) (Badge.canopy b l) := by
  obtain ⟨n,h⟩ := OrbitLaw.eventual_all (S := S)
  refine eventually_atTop.mpr ⟨n+1,fun l hl b => ?_⟩
  have : NeZero l := ⟨by omega⟩
  obtain ⟨X,f,c,d,hf,s,x,e⟩ := h l (by omega) b
  have v := S.bed l
  rw [Badge.canopy,beneath,← e]
  refine ⟨(S.gd l).isClosed_hull _,(S.gd l).stable_hull _,?_,
    v.fresh.hull_irred v.charted isIrreducible_singleton⟩
  refine ((Cup.Slim.range c v.charted d f).subset ?_).dim_red v.charted ((S.gd l).isClosed_hull _)
  exact GD.hull_min (singleton_subset_iff.mpr ⟨ratPt x,ptMap_ratPt ..⟩) hf.pt.isClosed_range s

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
