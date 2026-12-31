module

public import OAI.NumberTheory.Langlands.RepresentSylv
public import OAI.NumberTheory.Langlands.RawPP.Free
public import OAI.NumberTheory.Langlands.RawPP.Length.PPRank

/-!
# Realization of Sylvester rank by a ranked free system

The abelian-category realization follows by forming the graph category of
this system. Rank transfer lemmas (see `RawPP.Length.FreeLength`) then give functoriality
under rank-scaling transformations.
-/

public section

namespace OAI.NumberTheory.Langlands.IsSylv

universe u

/-- Sylvester a priori ranks can be realized.
See closure module for discharge. -/
class Realization : Prop where
  exists_rep {C : Ac.{u}} {G : Type} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
      {r : {X Y : C} → Mor X Y → G} (hr : IsSylv r) :
    ∃ S : RankPP C G, S.Free ∧ ∀ {X Y} (f : Mor X Y), S.len.rank f = r f

theorem exists_rep [Realization.{u}] {C : Ac.{u}}
    {G : Type} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
    {r : {X Y : C} → Mor X Y → G} (hr : IsSylv r) :
    ∃ S : RankPP C G, S.Free ∧ ∀ {X Y} (f : Mor X Y), S.len.rank f = r f :=
  Realization.exists_rep hr

end OAI.NumberTheory.Langlands.IsSylv
