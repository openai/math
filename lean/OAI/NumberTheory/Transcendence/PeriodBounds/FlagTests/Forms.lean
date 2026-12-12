module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Chart
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Bases of forms

The field-linear presentation of the filtrations (*Arithmetic estimates* B6).
A form is given by its coefficients. Thus a basis is a basis
in the literal sense (and yields invertible readout for any
module, even the trivial module).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

/-- A basis of linear forms. -/
abbrev Forms (K : Type) [Field K] (n : ℕ) :=
  Module.Basis (Fin n) K (Fin n → K)

namespace Forms

variable {K : Type} [Field K] {n : ℕ}

/-- Bottom filtration. -/
def bot (B : Forms K n) (b : Fin n → ℝ) (a : ℝ) :=
  Submodule.span K (B '' {i | b i ≤ a})

/-- Top filtration. -/
def top (T : Forms K n) (t : Fin n → ℝ) (a : ℝ) :=
  Submodule.span K (T '' {i | a ≤ t i})

/-- An adaptation at p is a basis with grades giving both filtrations. -/
def Adapt (B T : Forms K n) (p : Pos n) (E : Forms K n) (q : Pos n) : Prop :=
  bot E q.1 = bot B p.1 ∧ top E q.2 = top T p.2

variable {X : Type} [AddCommGroup X] [Module K X]

/-- Evaluate at x. -/
def readout (E : Forms K n) : (Fin n → X) ≃+ (Fin n → X) :=
  (((Pi.basisFun K (Fin n)).constr K).trans (E.constr K).symm).toAddEquiv

lemma readout_rfl (E : Forms K n) (x : Fin n → X) (i) :
    E.readout x i = (Pi.basisFun K (Fin n)).constr K x (E i) := rfl

lemma readout_eq (E : Forms K n) (x : Fin n → X) (i) :
    E.readout x i = ∑ j, E i j • x j := by
  rw [readout_rfl, Module.Basis.constr_apply_fintype]
  simp

variable (X)

def chart (B T : Forms K n) :
    Chart (X := X) (Y := Fin n → X) inferInstance inferInstance n :=
  ⟨B.readout, T.readout⟩

end Forms
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
