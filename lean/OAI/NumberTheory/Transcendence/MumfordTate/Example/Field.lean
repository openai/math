module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.FieldDefs
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Principal
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Independence
import OAI.NumberTheory.Transcendence.Groups.RSys.ISum
import OAI.NumberTheory.Transcendence.Fields.Core

/-!
# Application of the intersection theorem to the logarithms example
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

open Groups

variable {ι : Type} [DecidableEq ι] [Fintype ι]

lemma graded_category : (graded ι).Principal = hTate.Principal := by
  rw [graded, RSys.principal_eq_principal]
  exact ⟨.sum (.refl _) (.trivialSys ..), RSys.generatedBy_sum_left ..⟩

lemma graded_field : matrixField qbar (graded ι).P = baseTau := by
  rw [← RSys.periodField_principal, graded_category, RSys.periodField_principal,
    matrixField_hTate]
  rfl

variable {logs : ι → ℂ}

omit [DecidableEq ι] [Fintype ι] in
lemma independent_tau (hai : AlgebraicIndependent qbar (row logs)) :
    AlgebraicIndependent baseTau logs := by
  let f : Unit ⊕ ι → Option ι := Sum.elim (fun _ => none) some
  have hf : Function.Injective f := by
    rintro (_|_) (_|_) <;> simp [f]
  have e : row logs ∘ f = Sum.elim (fun _ => tatePeriod) logs :=
    funext (by rintro (_|_) <;> rfl)
  have a := hai.comp f hf
  rw [e, IntermediateField.ai_sum_iff, Set.range_const] at a
  exact a.2

lemma field_result {g p : RSys.Pred qbar HT}
    (hg : g.HasIntersection) (hp : p.TensorClosed) (hle : p ≤ g)
    (hs : g (system logs))
    (hgr : (system logs).Principal ⊓ p = (graded ι).Principal)
    (hai : AlgebraicIndependent qbar (row logs)) :
    FieldResult p logs := by
  have h := (hg.intersect (system logs).tensorClosed_principal hp
    (hg.tensor_closed.principal_le hs) hle).field_ld
  rw [hgr, RSys.periodField_principal, graded_field, RSys.periodField_principal,
    matrixField_eq] at h
  have a := independent_tau hai
  refine ⟨matrixField_eq logs, graded_field, graded_category, hgr.trans graded_category, h,
    a, h.algebraicIndependent_left a ?_⟩
  exact fun i => IntermediateField.subset_adjoin _ _ ⟨some i, rfl⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Example
