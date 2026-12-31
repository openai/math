module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Canonical
public import OAI.NumberTheory.Langlands.DG.Kar.Completion.Basic
import OAI.NumberTheory.Langlands.DG.Kar.Close
import OAI.NumberTheory.Langlands.Cuts.SplitCutsIdem

/-! # Using the precompletion as a tester model -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open _root_.CategoryTheory DG

theorem metal_idempotents (M : Metal) : IsIdempotentComplete M.C.Obj := by
  constructor
  intro X p h
  obtain ⟨Y,i,q,r,s⟩ := M.price.idempotent h
  exact ⟨Y,i,q,s,r⟩

/-- There is a completion of the tester; restriction of
representations to the precompletion presents the same enhanced
functor category up to quasi-equivalence. -/
theorem tester_completion {ι : Type} [Fintype ι] (S : Test ι) :
    ∃ D, ∃ i : Strict S.T D, Kar.Completion i ∧ ∀ M : Metal, (i.bar.pull M.C).QEquiv := by
  obtain ⟨D,i,h⟩ := Kar.exists_completion S.T
  refine ⟨_,_,h,fun M => ?_⟩
  have := metal_idempotents M
  exact h.universal _

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
