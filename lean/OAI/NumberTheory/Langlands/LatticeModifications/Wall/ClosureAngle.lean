module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis
public import OAI.NumberTheory.Langlands.AG.Concrete.Closure
public import OAI.NumberTheory.Langlands.AG.Cyclic
import OAI.NumberTheory.Langlands.AG.Concrete.LocalDegreeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleBasis

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space
open scoped AG.Concrete

local instance (G : Ground) : ChowField G.k := chowField G.k G.p

theorem Ground.basisTheorem (G : Ground) : G.Basis := by
  exact G.basis

theorem Ground.openSurjTheorem (G : Ground) : OpenSurjAPI G.k := by
  exact openSurjAPI G.k

theorem angleLawTheorem (R : Roster) : AngleLaw R := by
  have := R.basisTheorem
  have := R.openSurjTheorem
  exact angleLaw R

theorem wingIsolationTheorem (R : Roster) : WingIsolation R := by
  have := angleLawTheorem R
  exact AngleLaw.isolation

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
