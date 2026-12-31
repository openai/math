module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Decorate
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.TearProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WeftClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.FrillClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

/-! Bare center marker activation closure. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

variable (G : Wall.Ground)
    (n : ℕ) (E : Type) [Finite E]

@[scoped instance]
theorem activateDecorateLaw [Good (Space.pt G.k)] : Mosaic.DecorateLaw G.p G.k n E := by
  have := chowField G.k G.p
  exact Mosaic.decorateLaw _ _ _ _ (fun c _ =>
    Mosaic.TopTestLaw.top_test c (Space.pb.isPullback ..))

@[scoped instance]
theorem activateTearLaw [Good (Space.pt G.k)] : Mosaic.TearLaw G.p G.k n E := by
  have := chowField G.k G.p
  exact Mosaic.tearLaw ..

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
