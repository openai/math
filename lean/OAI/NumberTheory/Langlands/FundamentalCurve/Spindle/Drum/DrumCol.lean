module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CellCol
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Groove

/-!
# Columns of drums
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

attribute [local instance_reducible] Sheet.col

variable {ι : Type} [Fintype ι] [LinearOrder ι] {X Y : C}

namespace Drum

@[instance_reducible]
def col (d : Drum S ι X Y) (c : Col) : Drum S ι (c.eval X) (c.eval Y) where
  s := d.s.col c
  g := c.grade d.g
  μ := d.μ

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]

variable {d : Drum S ι X Y}

lemma Good.col (h : d.Good) (c : Col) : (d.col c).Good where
  board := h.board.col c
  cell i := by
    change Cell (d.s.col c) ((c.grade d.g).cut i)
    rw [copyRel.grade]
    exact (h.cell i).col c
  net i := by
    rw [block, ← (d.col c).g.range i] -- block
    change sumCell (d.s.col c) ((c.grade d.g).cut i) =
      rk ((c.grade d.g).cut i).range • d.μ i
    rw [copyRel.grade,(h.cell i).sumCol h.board,copySize,h.net,mul_smul,d.g.range,
      Nat.cast_smul_eq_nsmul]
  herm := h.herm


lemma Good.swap (h : d.Good) {c k : Col} (e : c.pos ≃ k.pos) :
    Groove (d.col c) (d.col k) (Col.swap e _) (Equiv.refl _) (Equiv.refl _) where
  rebill i := by
    refine ((Tied.swap d.s c k e).recut (a := Col.swap e _) (Col.swap e _).hom_inv).rebill
      ((h.col c).cell i) ?_
    intro x y
    change (k.grade d.g).cut i _ _ ↔ (c.grade d.g).cut i _ _
    rw [Col.cut_grade,Col.cut_grade, ← e.forall_congr_right]
    refine forall_congr' fun j => ?_
    rw [← Mor.seq_apply,← Mor.seq_apply]
    change d.g.cut i
      (Mor.act ((c.pack X).map ((k.pack X).re e) (aid _) ≫ₐ ((k.pack X).re e).proj j) x)
      (Mor.act ((c.pack Y).map ((k.pack Y).re e) (aid _) ≫ₐ ((k.pack Y).re e).proj j) y) ↔ _
    simp

end Drum
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
