module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Traffic
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
import OAI.NumberTheory.Langlands.AG.GD.CartAcyclic
import OAI.NumberTheory.Langlands.AG.TupleAcyclic
import OAI.NumberTheory.Langlands.LatticeModifications.BranchPerfect

/-!
# Acyclicity of traffic at positive finite levels
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space

variable {R : Roster} (S : Shape R)
variable [BM (Space R.k)] [Biv (Space R.k)]
variable [Zariski S.auxiliary] [JetAcyclic R.p R.k R.n R.E]

lemma free_traffic (m : ℕ) [NeZero m] :
    (S.traffic m).Acyclic := by
  have : Zariski (S.uTrim m) := by
    unfold uTrim hall
    infer_instance
  apply GD.Acyclic.action
  apply GD.Acyclic.tuple
  intro _
  rw [throttle, ← Nat.cast_add]
  exact JetAcyclic.acyclic ((NeZero.pos m).trans_le (Nat.le_add_right _ _))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
