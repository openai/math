module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Basin
public import OAI.NumberTheory.Langlands.AG.DimAPI

/-! # Dimensional data of the raw exchange incidence -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space
variable {R : Roster} {S : Shape R} (r : S.Rattle)

structure Reeds : Prop where
  rep : PQPRep r.flow
  size {m l : ℕ} [NeZero l] (k : S.Fits m l) :
    PerfectQP (r.basin k) ∧ DimLE (r.basin k) (S.overhead l + S.dim)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
