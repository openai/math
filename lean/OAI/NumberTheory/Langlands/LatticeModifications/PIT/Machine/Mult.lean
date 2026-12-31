module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.Graded.Knot

/-! # Value of a packet product -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {I : Type} (M : Machine I) (i : I)

/-- Product on wire values. -/
def Machine.mult (p q : Pkt (M.N i) Grade) :
    Mor (M.wire i p ⊗ₒ M.wire i q) (M.wire i (p.mul q)) :=
  bipro.lift fun j =>
    M.off i p j.1 ⊗ₐ M.off i q j.2 ≫ₐ (M.R i).knot (p.term j.1) (q.term j.2)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
