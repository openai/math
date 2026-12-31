module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Consort
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Consort.Read

/-! # Infinity cost comparison -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

open _root_.NumberField GlobalLanglandsGroup
open scoped Period.Canonical LocalWD.Canonical
attribute [local instance] spine

theorem comparison {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {I L : Type} [Fintype I] [Fintype L] {ι : QpBar p ≃+* ℂ}
    (s : Consort F ι I) (r : Consort F ι L) (v : InfinitePlace F) (k : ℕ) :
    s.Bound r v k ∧ s.Regular r v := by
  have := reciprocitySpine
  have := backbone
  exact ⟨s.bound_of r v k, s.regular_of r v⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bells
