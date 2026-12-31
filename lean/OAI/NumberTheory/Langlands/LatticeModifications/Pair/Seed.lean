module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program

/-!
# Pairing seeds

P4 §91. A seed can be observed on a grid, including after adding spectators.
Its observed wires have explicit representatives. This file states the interface
for evaluating charges on positive quotients of such a seed by programs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

/-- Explicit wire layout of a seed, including a repeated left box. -/
structure Layout (S : Ac) (s : GridShape) where
  wire : s.Label → S
  edge (t : s.Test) (n : ℕ) : Mor (wire (s.atTerm t n)) (wire (s.atTerm t (n + 1)))
  box : s.Label

variable {S : Ac.{0}} [Tensor S] {s : GridShape} {C : TriCat.{0}} {E : Ac.{0}}

/-- Explicit cut data at spectator `b`. -/
abbrev Layout.Mask [Abel S] (L : Layout S s) (b : S) :=
  ∀ i, Sb (L.wire i ⊗ₒ b)

/-- A seed, acting on spectators by `w`; `real` realizes explicit data
in grid observations. -/
structure Seed (L : Layout S s) (G : Grid s C E) where
  w : AF S C.ac
  real : AF S E
  compare (i : s.Label) : AI ((tLeft (L.wire i)).seq real) (w.seq (G.eval i))

namespace Seed

variable {L : Layout S s} {G : Grid s C E} (a : Seed L G)

/-- Identification used to read the explicit data. -/
def run (i : s.Label) (b : S) :
    IsoA (a.real (L.wire i ⊗ₒ b)) (G.eval i (a.w b)) :=
  (a.compare i).app b

variable [Abel S] [Abel E]

def output {b : S} {T : C.ac} (q : Mor (a.w b) T) (i : s.Label) :
    Mor (a.real (L.wire i ⊗ₒ b)) (G.eval i T) :=
  (a.run i b).hom ≫ₐ (G.eval i).map q

/-- A positive quotient presents these masks. -/
structure Presents {b : S} {T : C.ac} (U : L.Mask b) (q : Mor (a.w b) T) : Prop where
  epi : G.Epi q
  ker (i : s.Label) : (a.output q i).ker = a.real.sub (U i)

/-- The masks are realizable. -/
def Positive {b : S} (U : L.Mask b) : Prop :=
  ∃ T, ∃ q : Mor (a.w b) T, a.Presents U q

variable {R : Type*} [AddCommMonoid R] [PartialOrder R] (σ : Scale S R)

structure Good : Prop where
  grid : G.Good
  exact : a.real.Exact
  detects (X : S) : aid (a.real X) = 0 ↔ σ.ℓ X = 0
  pos (b : S) : G.Pos (a.w b)
  edge (b : S) (t : s.Test) (n : ℕ) :
    (a.run _ b).hom ≫ₐ G.edge (a.w b) t n =
    a.real.map (L.edge t n ▷ₐ b) ≫ₐ (a.run _ b).hom
  amplify {B b : S} {T : C.ac} {U : L.Mask b} {q : Mor (a.w b) T} :
    σ.bat B → a.Presents U q →
    ∃ q' : Mor (a.w (B ⊗ₒ b)) T, a.Presents (fun i => amp B (U i)) q'

/-- Interface for one charge at one (possibly nested) length level, P4 `pair:program`. -/
structure Valid (χ : C.ac → R) (p : Program (L.wire L.box))
    (P : Cert (L.wire L.box)) : Prop where
  battery : σ.bat p.bat
  closed : P.Closed σ
  length {b : S} {U : L.Mask b} {T : C.ac} {q : Mor (a.w b) T} :
    a.Presents U q → P (U L.box) →
    χ T = σ.ℓ (p.after (U L.box)).quot
  exact {b : ℕ → S} (U : ∀ n, L.Mask (b n)) (d : ∀ n, Mor (b n) (b (n + 1))) :
    (∀ n, a.Positive (U n)) →
    (∀ n, P (U n L.box)) →
    (∀ i, σ.ℓ.NExactMod (fun n => L.wire i ◁ₐ d n) (fun n => U n i)) →
    σ.ℓ.NExactMod (fun n => p.wire ◁ₐ d n) (fun n => p.after (U n L.box))

end Seed
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
