module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Brick
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.PanelSlice
public import OAI.NumberTheory.Langlands.LatticeModifications.Transpose
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.LatticeModifications.PairProper
import OAI.NumberTheory.Langlands.LatticeModifications.PanelSliceProof
import OAI.NumberTheory.Langlands.LatticeModifications.BrickProof
import OAI.NumberTheory.Langlands.LatticeModifications.PanelCanonical
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Grass.Closure

/-! Panel closure. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E]

@[scoped instance]
theorem activatePanelNormalization : PanelNormalization p k n E := by
  have := chowField k p
  exact panelNormalized p k n E ⟨_, chain.canonical_normalized ..⟩

@[scoped instance]
theorem activateChainOrientationLaws : ChainOrientationLaws p k n E := by
  have := chowField k p
  exact chain.chainLaws ..

@[scoped instance]
theorem activatePairProper : PairProper p k n E := by
  have := chowField k p
  exact pairProper ..

@[scoped instance]
theorem activatePanelSliceLaw : PanelSliceLaw p k n E := by
  have := chowField k p
  exact chain.panelSliceLaw ..

@[scoped instance]
theorem activateBrickMass : chain.BrickMass p k n E := by
  have := chowField k p
  exact chain.brickMass ..

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
