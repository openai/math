module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.NormalizationClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Bare
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.Runway
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Meadow
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

/-! The two total orientations match in the overlapping case.
In particular, for an ordinary valid model as below,
with `Calibrated` on its skiff,
the unique orientation
of `Calibrated.orientation` thus also computes `Pass.flow` (from `model_pass`). -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source

open AG Space
open scoped AG.Concrete LatticeModifications.Concrete

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  {T : Trait S} {X : Model O T}

public theorem model_oriented (h : X.Valid) (hs : X.skiff.Valid)
    {θ : ECy X.space (O.fdim S.dim + 1)} (hθ : X.deck.Flow θ) :
    Oriented X.skiff θ := by
  have := R.basisTheorem
  have : Slick R.k := ⟨PerfectQP.bsmooth, etPull_flat⟩
  have : MeadowQP R.toGround := ⟨R.meadow_perfectQP⟩
  have p := model_pass h
  have e : θ = X.skiff.current :=
    p.flow.unique hθ (Model.Flows.deck_rain hs.flows p.firm.toValid)
  rw [e]
  intro _ _ _ hu hg
  exact hs.facts.eval hu hg

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source
