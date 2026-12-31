module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Coverage
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.GoodBoundsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanoramaClosure
import OAI.NumberTheory.Langlands.AG.Projective
import OAI.NumberTheory.Langlands.AG.AmpleClosure

/-! Concrete view coverage. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open _root_.CategoryTheory AG Space
open scoped AG.Concrete LatticeModifications.Concrete

theorem full_coverage (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E] :
    Panorama p k n E ∧ Coverage p k n E := by
  have := chowField k p
  have := AG.Concrete.ratBound p k
  have : QP (pt k) := (ProjMap.of_isIso (𝟙 (pt k))).qp
  exact ⟨inferInstance, coverage ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
