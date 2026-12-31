module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Boost
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value

/-!
# Evaluation of larger matrices
Integral matrices fire through their old evaluation then the boost's map;
also evaluate matrices from the boost itself.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open PIT
open scoped Ac

variable {I : Type} {M : Machine I} {i : I} {l : Lamp (M.bench i)} (e : Boost l)
variable {p q : Pkt (M.N i) Grade}

def tube (f : Mat (M.R i) e.active p q) :
    Mor (e.eval (M.wire i p)) (e.eval (M.wire i q)) :=
  ∑ j, ∑ k,
    e.eval.map (M.off i p j) ≫ₐ
      Ent.eval (f.at j k) ≫ₐ
      e.eval.map (M.into i q k)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
