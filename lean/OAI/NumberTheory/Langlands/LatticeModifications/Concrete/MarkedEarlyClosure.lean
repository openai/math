module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralLang
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPostmark
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.LatticeModifications.PostmarkProof
import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.Solution
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureLang

/-! Early closures independently of Chow theory. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG


variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E]

@[scoped instance]
theorem activateIntegralLang : IntegralLang p n E := by
  open scoped AG.Concrete in
  exact ⟨fun σ b => Gauge.solve_full σ b⟩

@[scoped instance]
theorem activatePostmarkAPI : PostmarkAPI p k n E := by
  exact postmarkAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
