module

public import OAI.NumberTheory.Langlands.TriCat
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cut stabilities and basic notation

Price structure as in P4, isolated from enhancement data.
This core file also fixes notation for truncations and tests `Price.r`.
Phase units are turns of π radians.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits

/-- A bounded system of nested cuts. `High p` is the aisle `>p`, `Low p` is `≤p`. -/
@[ext] structure Cuts (C : TriCat.{0}) where
  High : ℝ → C → Prop
  Low : ℝ → C → Prop
  high_iso {X Y p} : High p X → (X ≅ Y) → High p Y
  low_iso {X Y p} : Low p X → (X ≅ Y) → Low p Y
  high_susp {X Y p} : C.susp X Y → (High (p + 1) Y ↔ High p X)
  low_susp {X Y p} : C.susp X Y → (Low (p + 1) Y ↔ Low p X)
  orth {X Y p} : High p X → Low p Y → ∀ f : X ⟶ Y, f = 0
  high_mono {p q X} : High q X → p ≤ q → High p X
  low_mono {p q X} : Low p X → p ≤ q → Low q X
  exists_cut (p : ℝ) (X : C) : ∃ A B, High p A ∧ Low p B ∧ C.ext A X B
  bounded (X : C) : ∃ a b, High a X ∧ Low b X

namespace Cuts

variable {C : TriCat.{0}} (P : Cuts C)

/-- Closed lower phase bound. -/
def Ge (p : ℝ) (X : C) : Prop := ∀ ⦃a⦄, a < p → P.High a X

/-- Band `(a,b]`. -/
def Ioc (a b : ℝ) (X : C) : Prop := P.High a X ∧ P.Low b X

/-- Band `[a,b]`. -/
def Icc (a b : ℝ) (X : C) : Prop := P.Ge a X ∧ P.Low b X

/-- A triangle cutting at `p`. -/
def IsCut (p : ℝ) (A X B : C) : Prop := P.High p A ∧ P.Low p B ∧ C.ext A X B

/-- A choice of upper piece at `p`. -/
def upper (p : ℝ) (X : C) : C := (P.exists_cut p X).choose

/-- A choice of lower piece at `p`. -/
def lower (p : ℝ) (X : C) : C := (P.exists_cut p X).choose_spec.choose

theorem cut (p : ℝ) (X : C) : P.IsCut p (P.upper p X) X (P.lower p X) :=
  (P.exists_cut p X).choose_spec.choose_spec

/-- Piece on a closed-right interval. -/
def piece (a b : ℝ) (X : C) : C := P.lower b (P.upper a X)

end Cuts

/-- Phase direction at `p`. -/
def ray (p : ℝ) : ℂ := Complex.exp ((Real.pi * p : ℝ) * Complex.I)

/-- Projection onto the ray at `p`. -/
def turnRe (p : ℝ) (z : ℂ) : ℝ := (ray (-p) * z).re

/-- Imaginary part relative to `p`. -/
def turnIm (p : ℝ) (z : ℂ) : ℝ := (ray (-p) * z).im

/-- Cut stability. -/
@[ext] structure Price (C : TriCat.{0}) extends Cuts C where
  /-- Charge, as an additive function on objects. -/
  Z : C → ℂ
  add {A X B} : C.ext A X B → Z X = Z A + Z B
  sector {a b X} : a < b → b < a + 1 → High a X → Low b X → ¬ IsZero X →
    ∃ p ∈ Set.Ioc a b, 0 < ‖Z X‖ ∧ Z X = (‖Z X‖ : ℂ) * ray p

namespace Price

variable {C : TriCat.{0}} (P : Price C)

/-- High charge imaginary part, relative to threshold. -/
def D (p : ℝ) (X : C) : ℝ := turnIm p (P.Z (P.upper p X))

/-- Window measurement: projected charge of the unit band. -/
def r (p : ℝ) (X : C) : ℝ := turnIm p (P.Z (P.piece p (p + 1) X))

end Price
end OAI.NumberTheory.Langlands
