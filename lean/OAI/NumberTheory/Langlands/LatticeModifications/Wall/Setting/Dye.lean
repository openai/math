module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting
public import OAI.NumberTheory.Langlands.Plaques.WeightFD

/-!
# Masks at one sector

All labels here belong to the joint-slot setting. Unary applications also
use this convention.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Setting
open Plaques Set MulOpposite

variable {R : Roster} {D : Setting R} {α β : Type}

/-- Activation mask (sector, cut plaques by color). -/
@[ext] structure Dye (D : Setting R) (α : Type) where
  mass : ℤ
  cut : α → Set D.D

namespace Dye

/-- All selected colors jointly fit on one independent plaque. -/
structure Ok (x : D.Dye α) (U : Subgroup R.JAll) (O : Set R.JAll) : Prop where
  disjoint {i k} : i ≠ k → Disjoint (x.cut i) (x.cut k)
  coin (i) : D.plaques.Coin U O (x.cut i)
  total : D.plaques.Coin U O (⋃ i, x.cut i)

/-- Compatibility relation. The marker change j takes low markings into
the high marking convention, translating sector numbers by shift.
Plaques are pulled back with j⁻¹ to express in the low convention.
Then we saturate by the low level.
-/
structure Reads (hi : D.Dye α) (j : R.JAll) (shift : ℤ)
    (g : α → Option β) (lo : D.Dye β) (U : Subgroup R.JAll) : Prop where
  mass : hi.mass = lo.mass + shift
  cut (k) : lo.cut k =
    flood U ((op j⁻¹ • ·) ⁻¹' ⋃ i, ⋃ _ : g i = some k, hi.cut i)

def one (δ : ℤ) (b : Set D.D) : D.Dye Unit where
  mass := δ
  cut _ := b

end Dye
end Setting
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
