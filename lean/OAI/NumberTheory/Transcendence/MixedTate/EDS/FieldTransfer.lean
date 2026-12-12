module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.FieldDefs
public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Inputs
public import OAI.NumberTheory.Transcendence.MixedTate.OverOne
import OAI.NumberTheory.Transcendence.MixedTate.EDS.Transfer
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-!
# Numerical EDS over F₁ and extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS

open Curves

open Hoffman

private theorem pi_sq (m : MZVOverOne) : (Real.pi : ℂ)^2 ∈ F1 := by
  have : mzvField ⊓ F1 = _ := m.intersection
  exact (show mzvField ⊓ F1 ≤ F1 from inf_le_right)
    (by rw [this]; exact IntermediateField.subset_adjoin _ _ rfl)

theorem OverOne.assemblyStep
    (sound : Sound) (gen : Generation) (mz : MZVSeries) (m : MZVOverOne) :
    OverOne :=
  specialized_of_ai sound gen mz m.independent ⟨⟨_,pi_sq m⟩, rfl⟩

theorem OverDirichlet.assemblyStep
    (sound : Sound) (gen : Generation) (mz : MZVSeries)
    (m : MZVOverOne) (d : DirichletOverOne) :
    OverDirichlet := by
  have hp := dirichletField.algebraMap_mem (⟨_, pi_sq m⟩ : F1)
  refine specialized_of_ai sound gen mz ?_ ⟨⟨_, hp⟩, rfl⟩
  let D (i : DLIndex.Nontriv) := i.val.val
  let L := F1 ⊔ mzvField
  let : Algebra F1 L := (IntermediateField.inclusion le_sup_left).toAlgebra
  let : IsScalarTower F1 L ℂ := .of_algebraMap_eq (by intros; rfl)
  have h : AlgebraicIndependent F1 (Sum.elim D genS) := by
    refine m.independent.sumElim_of_tower (S := L) ?_ d.nontriv
    rintro _ ⟨i,rfl⟩
    suffices hi : genS i ∈ mzvField from ⟨⟨_, (show mzvField ≤ L from le_sup_right) hi⟩, rfl⟩
    rcases i with k|w
    · have hn : 2 ≤ 2*k+3 := by omega
      have tz := mzv_mem_field (s := [2*k+3]) (by simp [Hoffman.Admissible])
      rw [mz.2.2 _ hn] at tz
      simpa [genS] using tz
    · exact mzv_mem_field (admissible_digits w.val)
  have h' : AlgebraicIndependent F1 (Sum.elim genS D) := by
    rw [show Sum.elim genS D = Sum.elim D genS ∘ Sum.swap by funext x; cases x <;> rfl]
    exact h.comp _ (Equiv.sumComm _ _).injective
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp h').2

end OAI.NumberTheory.Transcendence.MixedTate.EDS
