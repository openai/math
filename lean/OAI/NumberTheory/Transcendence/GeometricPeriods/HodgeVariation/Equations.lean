module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Groups.Group.Model


@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.GeometricPeriods

open Groups Matrix

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Bound on first Hodge indices. -/
def Reach (M : MHS n) (b : ℕ) : Prop :=
  ∀ i, M.piece i ≠ ⊥ → i.1.natAbs ≤ b

/-- A summand ℚ(1), by rational inclusion and retraction
respecting the Deligne action. -/
def Ballast (M : MHS n) : Prop :=
  ∃ (i : Matrix n Unit ℂ) (p : Matrix Unit n ℂ),
    IsRationalPoint ℚ i ∧ IsRationalPoint ℚ p ∧ p * i = 1 ∧
    ∀ z, (M.action z).val * i = hodgeChar (-1, -1) z • i ∧
      p * (M.action z).val = hodgeChar (-1, -1) z • p

variable (G : Subgroup (GL n ℂ))

/-- Ideal generated in degree ≤ d. -/
def MarkedDegree (K : Type) [Field K] [Algebra K ℂ] (d : ℕ) : Prop :=
  Ideal.span {p | p ∈ GLRelations K (G : Set (GL n ℂ)) ∧ p.totalDegree ≤ d} =
    GLRelations K (G : Set (GL n ℂ))

/-- Rational line in a fixed tensor expression, with stabilizer G. -/
def LineTest (e : TensorExpr) : Prop :=
  ∃ v : e.idx n → ℚ, v ≠ 0 ∧
    (∀ g, g ∈ G ↔
      (e.eval g).val *ᵥ (algebraMap ℚ ℂ ∘ v) ∈ ℂ ∙ (algebraMap ℚ ℂ ∘ v)) ∧
    ∀ {A : Type} [CommRing A] [Algebra ℚ A] (g : GL n A),
      g ∈ modelPoints ℚ G A ↔
        ∃ a : Aˣ, (e.eval g).val *ᵥ (algebraMap ℚ A ∘ v) = (a : A) • (algebraMap ℚ A ∘ v)

/-- Rational tensor with stabilizer G. In particular for G=M.mt
it's fixed by M.action, i.e., Hodge. -/
def TensorTest (e : TensorExpr) : Prop :=
  ∃ v : e.idx n → ℚ, v ≠ 0 ∧
    (∀ g, g ∈ G ↔ (e.eval g).val *ᵥ (algebraMap ℚ ℂ ∘ v) = algebraMap ℚ ℂ ∘ v) ∧
    ∀ {A : Type} [CommRing A] [Algebra ℚ A] (g : GL n A),
      g ∈ modelPoints ℚ G A ↔
        (e.eval g).val *ᵥ (algebraMap ℚ A ∘ v) = algebraMap ℚ A ∘ v

class Sounding : Prop where
  /-- Rank recorded by arbitrary basis-index type: single fixed
  expression, not just finite-list. -/
  fixed (n : Type) [DecidableEq n] [Fintype n] (b : ℕ) :
    ∃ (d : ℕ) (e f : TensorExpr), ∀ M : MHS n, Reach M b →
      MarkedDegree M.mt ℚ d ∧ MarkedDegree M.mt ℂ d ∧
      LineTest M.mt e ∧ (Ballast M → TensorTest M.mt f)
  /-- Rank bounded by r: finite list (number coordinates from 0). -/
  bounded (r b : ℕ) :
    ∃ (d : ℕ) (l : List TensorExpr), ∀ m : ℕ, m ≤ r → ∀ M : MHS (Fin m), Reach M b →
      MarkedDegree M.mt ℚ d ∧ MarkedDegree M.mt ℂ d ∧
      (∃ e ∈ l, LineTest M.mt e) ∧ (Ballast M → ∃ e ∈ l, TensorTest M.mt e)

end OAI.NumberTheory.Transcendence.GeometricPeriods
