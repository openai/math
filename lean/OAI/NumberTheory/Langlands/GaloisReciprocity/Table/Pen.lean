module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Marker row indices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

/-- Markers in order. One J suffices by testing all submodules on its axis. -/
inductive Pen (k : ℕ)
| w (i : Fin k)
| u | j | z
deriving DecidableEq

variable {k : ℕ}

instance : Fintype (Pen k) where
  elems := Finset.univ.image Pen.w ∪ { .u, .j, .z }
  complete x := by cases x <;> simp

/-- Normalized log size. -/
def nlen (R M : Type) : ℝ := Real.log (Nat.card M) / Real.log (Nat.card R)

/-- Ambient **W** coefficient vectors only. -/
abbrev WX (R : Type) (k : ℕ) := Fin k → R

abbrev Ink (R : Type) (k : ℕ) := Pen k → R

abbrev Block (R : Type) [CommRing R] (k : ℕ) :=
  Submodule R (Ink R k)

variable {R : Type} [CommRing R]

/-- `block s` is the full submodule on coordinates `s`. -/
def block (s : Set (Pen k)) : Block R k where
  carrier := {v | ∀ i ∉ s, v i = 0}
  add_mem' hx hy i h := by rw [Pi.add_apply, hx i h, hy i h, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r _ hx i h := by rw [Pi.smul_apply, hx i h, smul_zero]

@[simp]
lemma mem_block {s : Set (Pen k)} {v : Ink R k} :
    v ∈ block s ↔ ∀ i ∉ s, v i = 0 := Iff.rfl

/-- Unit marker vector. -/
def nib (i : Pen k) : Ink R k := Pi.single i 1

/-- W vector in marker space. -/
def wav : WX R k →ₗ[R] Ink R k where
  toFun a := fun
    | .w i => a i
    | _ => 0
  map_add' a b := by ext i; cases i <;> simp
  map_smul' r a := by ext i; cases i <;> simp

/-- marker vector named by a dynamic index. -/
def mark (a : WX R k) (u : R) (h : Bool) : Ink R k :=
  nib .z + wav a + u • nib .u + if h then nib .j else 0

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
