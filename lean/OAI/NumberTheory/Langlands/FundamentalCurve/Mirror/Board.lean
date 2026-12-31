module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Grid
public import OAI.NumberTheory.Langlands.BiproData.On.Basket

/-!
# Finite grids on biproducts

Summands are all copies of the same object.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Space
open scoped Ac

variable {C : Ac} [Space C] {G : Type}

/-- Biproduct equipped with grid coordinates. -/
structure Board (G : Type) (X : C) where
  cell : C
  split : BiproData.On (fun _ : G => cell) X

namespace Board

variable {X : C} (b : Board G X) [Finite G]

/-- Diagonal operators at the cells. -/
def mark (f : G → K0) :=
  b.split.desc fun p => scalar _ (f p) ≫ₐ b.split.incl p

@[simp] theorem incl_mark (p f) :
    b.split.incl p ≫ₐ b.mark f = scalar _ (f p) ≫ₐ b.split.incl p := by
  simp [mark]

theorem mark_const (c : K0) : b.mark (fun _ => c) = scalar X c :=
  b.split.ext_out fun p => by rw [incl_mark, nat]

def marks : (G → K0) →ₐ[K0] Mor X X where
  toFun := b.mark
  map_one' := (b.mark_const 1).trans (map_one _)
  map_zero' := (b.mark_const 0).trans (map_zero _)
  map_add' f g := b.split.ext_out fun p => by
    rw [Mor.seq_add, incl_mark, incl_mark, incl_mark, Pi.add_apply,
      map_add, Mor.add_seq]
  map_mul' f g := b.split.ext_out fun p => by
    rw [incl_mark, Pi.mul_apply, map_mul, Mor.mul_def, Mor.seq_assoc,
      Mor.mul_def, ← Mor.seq_assoc (b.split.incl p), incl_mark,
      Mor.seq_assoc, incl_mark]
  commutes' := b.mark_const

variable [AddCommGroup G]

/-- Translations. -/
def step (u : G) := b.split.desc fun p => b.split.incl (p + u)

omit [Space C] in
@[simp] theorem incl_step (p u) :
    b.split.incl p ≫ₐ b.step u = b.split.incl (p + u) := by
  simp [step]

/-- Grid of a board. -/
def grid : Grid G X where
  mark := b.marks
  shift := b.step
  shift_zero := b.split.ext_out fun p => by simp
  shift_shift u v := b.split.ext_out fun p => by
    rw [← Mor.seq_assoc, incl_step, incl_step, incl_step, add_assoc]
  shift_mark u f := b.split.ext_out fun p => by
    change _ ≫ₐ _ ≫ₐ b.mark f = _ ≫ₐ b.mark _ ≫ₐ _
    rw [← Mor.seq_assoc, ← Mor.seq_assoc (b.split.incl p),
      incl_step, incl_mark, incl_mark, Mor.seq_assoc, incl_step]

theorem incl_move (p u f) :
    b.split.incl p ≫ₐ b.grid.move u f = f p • b.split.incl (p + u) := by
  change _ ≫ₐ b.mark f ≫ₐ b.step u = _
  rw [← Mor.seq_assoc, incl_mark, Mor.seq_assoc, incl_step, smul_eq, nat]

end Board
end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
