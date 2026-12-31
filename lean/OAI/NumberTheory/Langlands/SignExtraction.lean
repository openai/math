module

public import OAI.NumberTheory.Langlands.FlagSeparation
public import OAI.NumberTheory.Langlands.Walsh.Walsh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Sign extraction (interface)

Quantitative bound getting a large first-moment displacement from the
seed switching bound. For P4.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

namespace MatIso

variable {I κ : Type*} [Finite I] [Finite κ]

/-- Character on an address. -/
def character (addr : I → κ → Bool) (y : κ → Bool) : MatIso I I := by
  classical
  letI := Fintype.ofFinite I
  let m := Matrix.diagonal (fun i => Walsh.chi y (addr i))
  have h : m * m = 1 := by simp [m, Matrix.diagonal_mul_diagonal, Walsh.chi_self]
  exact ofInverse m m h h

variable (addr : I → κ → Bool) (y z : κ → Bool)

theorem mat_character [d : DecidableEq I] :
    (character addr y).mat = Matrix.diagonal (fun i => Walsh.chi y (addr i)) := by
  rw [Subsingleton.elim d (fun i j => Classical.propDecidable (i = j))]
  rfl

@[simp] theorem symm_character : (character addr y).symm = character addr y := rfl

theorem character_trans :
    (character addr y).trans (character addr z) = character addr (Walsh.xor y z) := by
  classical
  let := Fintype.ofFinite I
  apply MatIso.ext
  rw [mat_trans, mat_character, mat_character, mat_character, Matrix.diagonal_mul_diagonal]
  simp only [Walsh.xor_chi]
  congr 1
  funext i
  exact mul_comm _ _

theorem character_zero : character addr (fun _ => false) = refl I := by
  classical
  apply MatIso.ext
  simp [mat_character, mat_refl]

end MatIso

open scoped BigOperators

namespace NFlag

/-- First moment displacement, averaged over all characters of the address.
Un-normalized. -/
def avgSign {A : Ac} [Abel A] [Measured A] [QLinear A] {n : ℕ} {P : A}
    {I κ : Type*} [Finite I] [Finite κ] [Fintype (κ → Bool)]
    (F : NFlag n (Sb (copies I P))) (addr : I → κ → Bool) : ℝ :=
  𝔼 y, F.d1 (F.along ((MatIso.character addr y).iso P))

end NFlag

namespace Law

open InformationTheory.Langlands

abbrev Slots (ι : Type*) (k : ℕ) := ι → Fin k → Bool

open Real

universe u

class SignAPI : Prop where
  bound (B : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ k₀, ∀ k : ℕ, k₀ ≤ k →
    ∀ (ι : Type) [Fintype ι] (n : ℕ), Fintype.card ι = 2^n → ∀ i : ι,
    ∃ b : KraftBook (Matrix (Slots ι k) (Slots ι k) ℚ),
      ∀ (A : Ac.{u}) [Abel A] [Measured A] [QLinear A] {P : A} {m : ℕ}
        (F : NFlag m (Sb (copies (Slots ι k) P))),
        b.All (fun M t => F.MatLoss M (B * (t + Nat.log 2 k))) →
        k * (2:ℝ)^n ≤ B * F.switchRms ^ 2 →
        √(k / log k) * len A (copies (Slots ι k) P) ≤ C * F.avgSign (fun x => x i)

end Law
end OAI.NumberTheory.Langlands
