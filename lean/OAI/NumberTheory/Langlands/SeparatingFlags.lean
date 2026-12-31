module

public import OAI.NumberTheory.Langlands.AbelArray
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Separating flags

Paper 1, `amb:separation`. Used with C the neutral category.
`SepAt C D ε` is the assertion for this copy count and tolerance. Finsets in
place of lists (order and duplicates do not affect tests). `Unimod` says the
matrix and its inverse have integral entries.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands

/-- Matrix request on some number of blocks of I copies each. -/
structure SepReq (I : Type*) [Finite I] where
  k : ℕ
  pos : 0 < k
  g : MatIso (Fin k × I) (Fin k × I)

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]

/-- Normalized displacement on repeats. -/
def SepReq.disp {I : Type*} [Finite I] {E : C} (r : SepReq I)
    (F : Score (Sb (copies I E))) : ℝ :=
  (F.replicate (Fin r.k)).nd2 (r.g.act (F.replicate (Fin r.k)))

variable (C)

def SepAt (D : ℕ) (ε : ℝ) : Prop :=
  ∀ s : Finset (SepReq (Fin D)), s.card ≤ Real.log D → (∀ r ∈ s, r.g.Unimod) →
    ∃ E : C, ∃ F : Score (Sb (copies (Fin D) E)),
      len C E = 1 / D ∧ F.InRange (-20) 20 ∧ 0.10 ≤ F.switch ∧
      ∀ r ∈ s, r.disp F ≤ ε + 2 * √(Real.log r.k / Real.log D)

/-- Separating flags in C. -/
def Separating : Prop := ∀ ε > 0, ∀ᶠ D in atTop, SepAt C D ε

end OAI.NumberTheory.Langlands
