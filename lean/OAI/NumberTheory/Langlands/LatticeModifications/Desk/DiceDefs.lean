module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Desk
open Collapse

/-- A binary cut with buffers. As `i` increases the "yes" region
shrinks; the new region is even disjoint from the old "no". -/
structure Strip (P : Desk) (n : ℕ) where
  yes : ℕ → P.E
  no : ℕ → P.E
  sum {i : ℕ} (h : i ≤ n) : yes i + no i = P.top
  gap {i j : ℕ} (h : i ≤ j) (k : j ≤ n) :
    ∃ d, yes j + d = yes i ∧ no i + d = no j
  buffer {i j : ℕ} (h : i < j) (k : j ≤ n) : P.apart (no i) (yes j)

/-- A buffered binary tree of local formulas. -/
inductive Diced (P : Desk) (s : P.Script) (n : ℕ) : List P.E → ℕ → Prop
  | leaf {r d a} : P.Formula s r a → Diced P s n r d
  | node {r d} (l : P.Strip n) :
      Diced P s n (l.yes 0 :: r) d →
      Diced P s n (l.no n :: r) d →
      Diced P s n r (d+1)

end Desk
end OAI.NumberTheory.Langlands.LatticeModifications
