module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Frill
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Silk
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.TopTestLaw.TopTest
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.FrillProof
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.SilkProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WeftClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.CourtAPI.CourtClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.MassAPI.MassClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.VelvetAPI.VelvetClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Grass.Closure

/-!
# Closure: tile frill and recognition

Proofs relative to imported activations.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open AG
open scoped AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
  (n : ℕ) (E : Type) [Finite E]

attribute [local instance] Mosaic.VelvetAPI.proved Rialto.MassAPI.proved

@[scoped instance 100]
theorem mossVelvetLaw : Mosaic.MossVelvetLaw p k n E := by
  have := chowField k p
  exact Mosaic.mossVelvetLaw ..

@[scoped instance 100]
theorem mossLaw : Mosaic.MossLaw p k n E := by
  have := chowField k p
  have := Rialto.CourtAPI.proved
  exact Mosaic.mossLaw ..

@[scoped instance 100]
theorem loomFrillLaw [Grass.API] : Mosaic.LoomFrillLaw p k n E := by
  have := chowField k p
  exact Mosaic.loomFrillLaw ..

@[scoped instance 100]
theorem topTestLaw : Mosaic.TopTestLaw p k n E := by
  have := chowField k p
  have := Rialto.CourtAPI.proved
  exact Mosaic.topTestLaw ..

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
