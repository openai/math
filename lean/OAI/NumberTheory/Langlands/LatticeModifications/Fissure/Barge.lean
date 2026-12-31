module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Mercy
public import OAI.NumberTheory.Langlands.OrientKnot

/-! # Amplified market

Either packet operation (vendor or unblur) will land in this template.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure
open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {p : Lamps M} {i : I}

structure Entry (M : Machine I) (i : I) where
  a : Tokens
  b : Tokens
  receipt : Slip M i

namespace Entry

variable (z : Entry M i)
abbrev crowd := z.a ∪ z.b
def desk (Q : Plate p) : (p i).Cut (M.V i z.crowd) :=
  market p i z.a z.b (Q.signed i z.a z.receipt)
def offer (Q : Plate p) (x : Atom (M.N i) Grade)
    (e : deg z.crowd = x.g) : (p i).Cut (M.base i x) :=
  ((p i).eval.map ((M.R i).swing x e)).push ((p i).wr (z.desk Q) x.aux)
end Entry

/-- Manifest of a mixed cut. -/
def Manifest (slots : Finset ℕ) (Q : Plate p)
    {a : Pkt (M.N i) Grade} (z : a.idx → Entry M i)
    (L : (p i).Cut (M.wire i a)) :=
  (∀ j, Allocated slots (z j).a (z j).b ∧ (z j).receipt.Valid (z j).a) ∧
    ∃ e : ∀ j, deg (z j).crowd = (a.term j).g,
      L = Finset.univ.sup (fun j =>
        ((p i).eval.map (M.into i a j)).push ((z j).offer Q _ (e j)))

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
