module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.AG.AffSpace.AffineTotal
public import OAI.NumberTheory.Langlands.AG.QPFlat

/-!
# CourtyardAPI from Chow smooth axioms
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [FlatBasic k] [TotalChowAPI k] [QPFlatAPI k]

theorem courtyardAPI : CourtyardAPI k where
  layout {X ι _ _} h := by
    apply (QPFlatAPI.smooth_pt ..).mp
    rw [← Nat.card_eq_fintype_card,← zero_add (Nat.card ι)]
    exact h.bsmooth.comp (AffSpace.bsmooth _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
