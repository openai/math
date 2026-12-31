module

public import OAI.NumberTheory.Langlands.LatticeModifications.JetSpace
public import OAI.NumberTheory.Langlands.AG.PerfectionBasic
public import OAI.NumberTheory.Langlands.AG.Gr.FreeRep
import OAI.NumberTheory.Langlands.LatticeModifications.JetLinear
import OAI.NumberTheory.Langlands.LatticeModifications.Affine
import OAI.NumberTheory.Langlands.AG.Gr.Pilot.Pitch
import OAI.NumberTheory.Langlands.AG.Concrete.StageClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure

/-! # Free representations for jet groups -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.jet
open AG
open scoped Concrete

theorem exists_high (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    (n : ℕ) (E : Type) [Finite E] {l : ℕ} (hl : 0 < l) (N : ℤ) :
    ∃ r : Gr.FreeRep (jet p k n E l), r.High N := by
  have := Grass.api
  obtain ⟨D⟩ := linearGroup p k n E hl
  obtain ⟨r,h,_⟩ := D.exists_high N
  exact ⟨r,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.jet
