module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Gaussian residues
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

/-- Gaussian residues mod `N`. Use `QuadraticAlgebra.equivProd` for the coordinates. -/
abbrev Tint (N : ℕ) := QuadraticAlgebra (ZMod N) (-1) 0

instance instFintypeTint {N : ℕ} [NeZero N] : Fintype (Tint N) :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd _ _).symm

lemma card_tint (N : ℕ) [NeZero N] : Fintype.card (Tint N) = N ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd _ _), Fintype.card_prod, ZMod.card, sq]

/-- Reduction of Gaussian integers. -/
def reduceTint (N : ℕ) : GaussianInt →+* Tint N where
  toFun z := ⟨z.re, z.im⟩
  map_one' := by ext <;> simp <;> rfl
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp]
lemma re_reduceTint (N : ℕ) (z : GaussianInt) : (reduceTint N z).re = z.re := rfl

@[simp]
lemma im_reduceTint (N : ℕ) (z : GaussianInt) : (reduceTint N z).im = z.im := rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
