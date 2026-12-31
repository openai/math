module

public import OAI.NumberTheory.Langlands.LatticeModifications.Panorama
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.LatticeModifications.PanoramaProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.AG.PB.Upgrade
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.StageClosure
import OAI.NumberTheory.Langlands.AG.Concrete.GoodBoundsClosure

/-! # Approximation closure -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E]

@[scoped instance] theorem panoramaCtor : Panorama p k n E := by
  have := chowField k p
  have := AG.Concrete.ratBound p k
  have := ampleAPI
  have := Grass.api
  exact panorama p k n E (fun h => (PB.cell_homotopy k h).bhomotopy)

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
