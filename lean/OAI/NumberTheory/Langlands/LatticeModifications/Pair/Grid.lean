module

public import OAI.NumberTheory.Langlands.TriAc
public import OAI.CategoryTheory.Langlands.ExactChain

/-!
# Positive test grids

Interface used in P4 §91 for recognizing a quotient. A label stands for evaluation
on a line, or a direct sum thereof. A test typically stands for a Koszul resolution;
terms may include multiplicities. `eval` records only degree-zero cohomology. Through
positivity one can certify exactness of the tests.

Here and for the pairing programs all arrows are `Mor`, even in `TriCat`: objects are
written in `C.ac`; when converting from `C` use `pack` and `packMor`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

/-- Shape of a test grid. -/
structure GridShape where
  Label : Type
  Test : Type
  atTerm : Test → ℕ → Label

/-- A property of objects and a family of evaluation functors, with arrows
along tests. See `Grid.Good`. -/
structure Grid (s : GridShape) (C : TriCat.{0}) (E : Ac.{0}) where
  Pos : C.ac → Prop
  eval (i : s.Label) : AF C.ac E
  d (t : s.Test) (n : ℕ) : AT (eval (s.atTerm t n)) (eval (s.atTerm t (n + 1)))

namespace Grid

open CategoryTheory.Langlands

variable {s : GridShape} {C : TriCat.{0}} {E : Ac.{0}} (G : Grid s C E)

def edge (X : C.ac) (t : s.Test) (n : ℕ) :
    Mor (G.eval (s.atTerm t n) X) (G.eval (s.atTerm t (n + 1)) X) :=
  (G.d t n).app X

variable [Abel E] {X Y Z : C.ac}

/-- The chain evaluates pointwise to exact chains. -/
def Pointwise {A : ℕ → C.ac} (d : ∀ n, Mor (A n) (A (n + 1))) : Prop :=
  ∀ i : s.Label, ExactChain (fun n => (G.eval i).map (d n))

/-- Positive quotient. -/
structure Epi (q : Mor X Y) : Prop where
  source : G.Pos X
  target : G.Pos Y
  epic (i : s.Label) : ((G.eval i).map q).Epic

/-- Positive inclusion. -/
structure Mono (f : Mor X Y) : Prop where
  source : G.Pos X
  target : G.Pos Y
  monic (i : s.Label) : ((G.eval i).map f).Monic

/-- Pointwise cokernels pass all tests. -/
def Accepts (f : Mor X Y) : Prop :=
  ∀ t : s.Test, ExactMod (G.edge Y t)
    (fun n => ((G.eval (s.atTerm t n)).map f).range)

/-- Acknowledged positive cokernel. -/
structure Coker (f : Mor X Y) (q : Mor Y Z) : Prop extends G.Epi q where
  dom : G.Pos X
  exact (i : s.Label) : ExactA ((G.eval i).map f) ((G.eval i).map q)

open _root_.CategoryTheory Limits in
/-- Exactness calculus for a grid, including recognition. -/
structure Good : Prop where
  zero : G.Pos 0
  of_iso {X Y : C.ac} : G.Pos X → IsoA X Y → G.Pos Y
  ext {X Y Z : C.ac} : G.Pos X → G.Pos Z →
    C.ext (C.unpack X) (C.unpack Y) (C.unpack Z) → G.Pos Y
  cone {X Y Z : C.ac} {f : Mor X Y} {g : Mor Y Z} :
    C.tri f.untri g.untri → G.Mono f → G.Pos Z
  fiber {X Y Z : C.ac} {f : Mor X Y} {g : Mor Y Z} :
    C.tri f.untri g.untri → G.Epi g → G.Pos X
  short {X Y Z : C.ac} {f : Mor X Y} {g : Mor Y Z} :
    C.tri f.untri g.untri → G.Pos X → G.Pos Z →
    ∀ i, ShortExactA ((G.eval i).map f) ((G.eval i).map g)
  detect {X : C.ac} : G.Pos X → (∀ i, aid (G.eval i X) = 0) → IsZero (C.unpack X)
  tests {X : C.ac} : G.Pos X → ∀ t, ExactChain (G.edge X t)
  realize {X Y : C.ac} {f : Mor X Y} :
    G.Pos X → G.Pos Y → G.Accepts f →
    ∃ Z, ∃ q : Mor Y Z, G.Coker f q ∧ f ≫ₐ q = 0

end Grid
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
