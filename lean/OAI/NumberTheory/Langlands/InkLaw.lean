module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.DisjSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RatAbel
public import OAI.NumberTheory.Langlands.Law.Ink.Defs

/-!
# Ink solubility criteria
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Ink

open CategoryTheory.Langlands

open scoped Ac

variable {A K : Ac.{0}} [Abel K] [Measured K]

/-- Arbitrarily accurate Ink solutions on unit mass. -/
def Soluble (S : BiAF K A K) {ι κ : Type} [Fintype ι] {Y : κ → A}
    (k : ∀ t, Ink ι (Y t)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (X : K) (x : ι → Mor X X), len K X = 1 ∧ ∀ t, (k t).Near S x ε

variable [Abel A] [Tensor A] [Measured A]

/-- Despecialization criterion: reflect exact Ink solutions. -/
def Reflects (S : BiAF K A K) (X : K) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {Y : κ → A}
    (k : ∀ t, Ink ι (Y t)) (x : ι → Mor X X),
    (∀ t, (k t).Holds S x) → Soluble (tensorBi A) k

/-- Reflection of Ink solubility. -/
def ReflectsNear (S : BiAF K A K) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {Y : κ → A}
    (k : ∀ t, Ink ι (Y t)),
    Soluble S k → Soluble (tensorBi A) k

end OAI.NumberTheory.Langlands.Law.Ink

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Spec

/-- Specialization with rational coefficients. -/
abbrev ratAct {R S : Arith} {m : Map R S} (s : m.Spec) :=
  s.act.restrict R.ratClass.genT

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Spec
