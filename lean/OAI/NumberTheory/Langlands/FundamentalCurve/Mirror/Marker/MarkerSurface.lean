module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Marker

/-!
# Criterion for fullness via determinant saturation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED ED.Torsion ED.Code
open scoped Ac Space Matrix

namespace Marker

open Matrix

variable {n Λ : Type} [Fintype n]

abbrev Shifts (Λ n : Type) := Λ → Matrix n n ℤ
abbrev Rows₂ (n : Type) := Matrix n (Fin 2) ℤ
abbrev W₂ := Matrix (Fin 2) (Fin 2) ℤ

def wide (T : Shifts Λ n) (l : Λ) : Range n := fun p d =>
  0 < d - deg (T l) p ∧ ∀ l', 0 < d - deg (T l) p + deg (T l') p

def Positive (B : W₂) : Prop :=
  0 < B.det ∧ ∀ p ≠ 0, 0 < deg B p

def shifted (T : Shifts Λ n) (L : Rows₂ n) (B : W₂) (l : Λ) :=
  B + Lᵀ * T l * L

structure Suitable (T : Shifts Λ n) (L : Rows₂ n) (B : W₂) : Prop where
  cols (i) : (fun j => L j i) ≠ 0
  symm : B.IsSymm
  pos : Positive B
  each (l) : Positive (shifted T L B l)

variable [Division] [TorsionData] [Phases] {C : Ac.{0}} [Abel C] [Space C]

/-- All line restrictions of a surface tape admitted along the corresponding curve. -/
def Section {X : C} (A : Curves n X) (L : Rows₂ n) (B : W₂) (S : Tape Square X) : Prop :=
  ∀ p ≠ 0, ∀ a, ∀ f ∈ S,
    Line A (L *ᵥ p) (deg B p) (twist B 0 p a) (fun t => f (along p a t))

/-- Hypotheses of the multi-label saturation argument. -/
structure System [Measured C] [Fintype Λ] (T : Shifts Λ n)
    {X : Λ → C} (A : ∀ l, Curves n (X l)) : Prop where
  high (l) : High (wide T l) (A l)
  symm (l) : (T l).IsSymm
  moment {L B} (h : Suitable T L B) :
    ∑ l, ((shifted T L B l).det : ℝ) * len C (X l) =
      (B.det : ℝ) * ∑ l, len C (X l)
  surface {L B} (h : Suitable T L B) :
    ∃ S : ∀ l, Tape Square (X l),
      (∀ l, Section (A l) L (shifted T L B l) (S l)) ∧
      (B.det : ℝ) * (∑ l, len C (X l)) ≤ ∑ l, (S l).mass

class Saturation : Prop where
  upper {n : Type} [Fintype n] {C : Ac.{0}} [Abel C] [Space C] [Measured C]
      {X : C} {W} {A : Curves n X} (h : High W A) {L} {B : W₂} {S}
      (hs : Section A L B S) (hb : B.IsSymm) (hp : Positive B)
      (hw : ∀ p ≠ 0, L *ᵥ p ≠ 0 → W (L *ᵥ p) (deg B p)) :
    S.mass ≤ (B.det : ℝ) * len C X
  full {n Λ : Type} [Fintype n] [Fintype Λ] {C : Ac.{0}} [Abel C] [Space C] [Measured C]
      {X : Λ → C} {T : Shifts Λ n} {A : ∀ l, Curves n (X l)} (h : System T A) (l) :
    Full (wide T l) (A l)

end Marker

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
