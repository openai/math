module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Return requests (Paper IV)

For components in the escaped regime we can use just two cases of return of
countable coherent diagrams from a trimmed ultrapower (`law:rich`).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime

open ArithmeticIntersections Arith Arith.Tiling
open scoped Ac

/-- Data of a trimmed ultrapower. -/
structure TrimPower (R : Arith) where
  I : Type
  U : UFrame I
  ci : U.CI
  S : Arith
  L : Arith
  full : Full S
  trim : Trimmed S
  s : Map S L
  lim : ALim U (fun _ => R) s
  m : Map R S
  diagonal : Diagonal lim.pass m

/-- Two instances of countable coherent-diagram return (`admission`, lines 234–237):

* a neutral endomorphism with countably many shift towers (preserving rank);
* one subobject of a diagonal torsion (preserving its distances to countably many
  given subobjects). -/
def Reprise {R : Arith} (p : TrimPower R) : Prop :=
  (∀ (V : p.S.N) (f : Mor V V), Tiles f →
    ∃ W : R.N, ∃ g : Mor W W, Tiles g ∧ len R.N W = len p.S.N V) ∧
  ∀ (X : R.C) [IsTorsion X] [IsTorsion (p.m.c X)] (P : ℕ → Sb X) (Q : Sb (p.m.c X)),
    ∃ q : Sb X, ∀ i, dist (P i) q = dist (p.m.c.sub (P i)) Q

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime
