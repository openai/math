module

public import OAI.NumberTheory.Langlands.Sq.SqSquare

/-! Change codomain of subquotient. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

variable {C : Ac.{0}} [Abel C] {X A Y X' A' Y' : C}
variable (s : Sq X A) (i : IsoA Y A)

def redirect : Sq X Y :=
  s.seq (.mono i.hom i.hom_monic)

lemma redirect_hi : (redirect s i).hi = s.hi := by
  rw [redirect, Sq.seq_hi, Sq.mono_hi, i.hom_epic.range]
  rfl

lemma redirect_lo : (redirect s i).lo = s.lo := by
  rw [redirect, Sq.seq_lo, Sq.mono_lo]
  rfl

lemma redirect_has {x y} :
    (redirect s i).has x y ↔ s.has x (i.hom y) := by
  simp [redirect, Sq.seq_has]

lemma redirect_square (s' : Sq X' A') (i' : IsoA Y' A')
    {a : Mor X X'} {f : Mor A A'} {g : Mor Y Y'}
    (sq : s.Square s' a f)
    (comm : g ≫ₐ i'.hom = i.hom ≫ₐ f) :
    (redirect s i).Square (redirect s' i') a g := by
  intro x y h
  rw [redirect_has] at h
  rw [redirect_has, ← Mor.seq_apply, comm, Mor.seq_apply]
  exact sq h

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
