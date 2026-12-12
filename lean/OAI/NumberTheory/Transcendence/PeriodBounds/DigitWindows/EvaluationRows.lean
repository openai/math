module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.RibbonGates
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Digit-band cuts and evaluation rows (statements)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows

open Function
open scoped Matrix

section
variable [Digit]
local notation "p" => Digit.val

def multiples (I : Type) (K : Region) (j : ℕ) : AddSubgroup (Columns I K) :=
  (nsmulAddMonoidHom (p ^ j)).range

/-- Arithmetic per band, before taking limits.

* The lower digits on labels give quotient; kernel on wires is precisely
  the indicated multiples. Here K main band, L lower piece, H upper piece.
  Label maps: rise H → K and fall K → L. Wire maps: rise L → K
  and fall K → H. Also the complementary choice by swapping L and H.
* The corresponding killed subgroup.
* As the exponent varies, the exact log cardinality and strict inclusion.
-/
structure PowerCuts (I : Type) [Finite I] (K : Region) : Prop where
  split {L H : Region} (h : K.len = L.len + H.len) :
    Injective (rise I L K) ∧
    (rise I L K).range = multiples I K H.len ∧
    Exact (rise I L K) (fall I K H) ∧
    Surjective (fall I K H)
  killed {j : ℕ} (hj : j ≤ K.len) (x : Columns I K) :
    p ^ j • x = 0 ↔ x ∈ multiples I K (K.len - j)
  size {j : ℕ} (hj : j ≤ K.len) :
    Real.log (Nat.card (multiples I K j)) =
      Nat.card I * ((K.len - j : ℕ) * Real.log p)
  strict [Nonempty I] {j j' : ℕ} (h : j < j') (hj : j' ≤ K.len) :
    multiples I K j' < multiples I K j

/-- Evaluation at integral points: rows on coefficients, exponents `0` to `n-1`. -/
structure EvaluationBound {n : ℕ} (a : Fin n → ℤ) : Prop where
  evaluate (K : Region) (x : Columns (Fin n) K) (i : Fin n) :
    opZ K (Matrix.vandermonde a) x i =
      ∑ j : Fin n, (a i : Word K) ^ j.val * x j
  determinant :
    (Matrix.vandermonde a).det = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j - a i)
  joint (ha : Injective a) (K : Region) :
    (Matrix.vandermonde a).det ≠ 0 ∧
    Nat.card (opZ K (Matrix.vandermonde a)).ker ≤
      p ^ padicValNat p (Matrix.vandermonde a).det.natAbs

end

/-- *Arithmetic estimates* §5.1 (and *p-adic Schanuel* power cuts). -/
def WordClaim : Prop :=
  ∀ [Digit],
    (∀ (I : Type) [Finite I] (K : Region), PowerCuts I K) ∧
    (∀ (n : ℕ) (a : Fin n → ℤ), EvaluationBound a) ∧
    (∀ d : ℕ, 0 < d → ∃ a : Fin (d+1) → ℤ, Injective a ∧ a 0 = 0 ∧
      ∀ K : Region, 0 < K.len → ∃ x ≠ 0, opZ K (Matrix.vandermonde a) x = 0)

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows
