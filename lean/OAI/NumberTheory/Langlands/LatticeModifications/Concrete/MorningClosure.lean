module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Morning
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.GaleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Morning
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

/-!
# Closure for plain-layer specialization
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall AG Space
open scoped AG.Concrete

@[scoped instance]
public theorem morningAPI (R : Roster) : MorningAPI R := by
  constructor
  intro S l hl
  have h : S.clip l 1 = Brooke.plainClock S l := by
    refine QC.Sec.ext fun A x => ?_
    exact congrArg (core.proj R.p A) (pow_one _)
  refine ⟨Brooke.plain_perfect S l, Brooke.Bay.raw S l, ?_, ?_, ?_⟩
  · rw [h]
    exact Brooke.carries_origin S l
  · intro _ _
    rw [h]
    exact Brooke.plain_tick S l
  · intro _ _ hv
    exact ⟨(Brooke.model_plain S l hv).2, (Brooke.model_origin S l hv).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
