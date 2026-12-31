module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Strand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
public import OAI.NumberTheory.Langlands.LatticeModifications.Residual
public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.DimAPI

/-!
# Special cycle of an unlayered model

We use top Chow homology; i.e., cycles (compare `CycleAPI.rep_eq_zero`
and `ECyAPI`). The total strand fixes the orientation before specializing.

"Unlayered": over the raw plain layer, not an étale extension of it.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

variable {R : Roster} {S : Shape R} {l : ℕ} {T : Trait S}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)]

variable (S l) in
abbrev Shape.rawDim := S.overhead l + S.dim

namespace Model
variable (M : Model (Layer.plain S l) T)
variable [NeZero l]

def strandBase : CH (Layer.plain S l).space :=
  (S.strand l).eval (ptClass _)

/-- The total cycle of this model. -/
def TotalCurrent (y : CH M.space) : Prop :=
  y ∈ grade M.space (S.rawDim l + 1) ∧ push M.map y = strandBase

open Classical in
def foam : CH M.special.space :=
  if _ : Good M.space then (eulerAt M.param.sec M.spIncl).eval (Classical.epsilon M.TotalCurrent)
  else 0

structure Reflux : Prop where
  base : PerfectQP (S.atlas l)
  model : PerfectQP M.space
  model_dim : DimLE M.space (S.rawDim l + 1)
  surface : PerfectQP M.special.space
  surface_dim : DimLE M.special.space (S.rawDim l)
  base_prop : PQPProper M.special.base
  closed : ClosedImm M.spIncl
  range : Set.range (ptMap M.spIncl) = M.param.sec.zeroSet
  current : ∃! y, M.TotalCurrent y
  grade : M.foam ∈ grade M.special.space (S.rawDim l)
  push : push M.special.base M.foam = (S.atlasOp l).eval (ptClass _)

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
