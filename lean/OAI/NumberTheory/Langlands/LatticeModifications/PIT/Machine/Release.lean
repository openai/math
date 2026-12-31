module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

namespace Machine

variable (M) (i : I)

/-- Evaluation counit. -/
def release (p : Pkt (M.N i) Grade) :
    Mat (M.R i) (M.bench i).A (.atom 0 (M.wire i p)) p :=
  fun _ j =>
    (Car.mk (g := (p.term j).g) ((M.bench i).F.map (M.off i p j))).regrade (sub_zero _).symm

/-- Unit of evaluation. -/
def cap (a : M.N i) : Mor a (M.wire i (.atom 0 a)) :=
  ((M.R i).eta a).hom ≫ₐ M.into i (.atom 0 a) ()

def liftCap {a b} (f : (M.bench i).Arr a b) :
    Mat (M.R i) (M.bench i).A (.atom 0 a) (.atom 0 b) :=
  fun _ _ => Ent.ofEq _ _ rfl f

end Machine

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
