module

public import OAI.NumberTheory.Langlands.Panel.PanelBook
public import OAI.NumberTheory.Langlands.SparseDefs

/-! Bundling all the data behind a panel. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Panel

/-- All induced books satisfy sparsity. -/
def Sparse {Ω : Type} [Finite Ω] {C D : Ac.{0}}
    [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]
    (P : Panel Ω C D) : Prop := ∀ X, (P.book X).Sparse

/-- Bundled panel with distinguished object. -/
structure Bundle (Ω : Type) where
  C : Ac.{0}
  D : Ac.{0}
  [abelC : Abel C]
  [measuredC : Measured C]
  [completeC : LengthComplete C]
  [abelD : Abel D]
  [measuredD : Measured D]
  [completeD : LengthComplete D]
  panel : Panel Ω C D
  X : C

attribute [instance] Bundle.abelC Bundle.measuredC Bundle.completeC
  Bundle.abelD Bundle.measuredD Bundle.completeD

/-- Normalized bundle of chosen rate. -/
structure Normal (Ω : Type) (rate : ℝ) extends Bundle Ω where
  len_X : len C X = 1
  rate_eq : panel.rate = rate

end OAI.NumberTheory.Langlands.Panel
