module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum

/-!
# Two coupling bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


/-- Add a context at left; dust unchanged. -/
def raised (X : Badges) (d : Cell Badge) : Cell Badge := ⟨X ∪ d.A,d.G⟩

/-- Fresh increments under a second cell. -/
structure Liftable (F : Badges) (X : Badges) (H : Finset Badges) (d : Cell Badge) : Prop where
  fits : (raised X d).Fits F
  dis : Disjoint X d.A
  sub : H ⊆ F.powerset
  grains : Disjoint H d.G
  apart : ∀ Y ∈ H, Disjoint (X ∪ d.A) Y
  cross : ∀ Y ∈ H, ∀ Z ∈ d.G, Disjoint Y Z

variable {N : Ac.{0}} [Tensor N]

def null (w : Weave N Badge) (c : Cost N) (d : Cell Badge) := (w.cell d).null c

def gain (w : Weave N Badge) (c : Cost N) (d : Cell Badge) (X : Badges) :=
  null w c (raised X d) - c.rank (w.b.v X)

structure Coupling (F : Badges) (w : Weave N Badge) (c : Cost N) : Prop where
  dust {a d b : Cell Badge} : Liftable F a.A a.G d → Join a d b →
    ∀ u : Spigot (w.v d), c.rank u.carrier = 1 →
      null w c b - null w c a ≤
        Fintype.card (Bits a.G) * gain w c d a.A +
        ∑ e : Pair a.G, c.loss (w.gate (a.A ∪ e.j) d u)

  square {n : ℕ} {j : Fin n → Badges} {X d} :
    Liftable F X (univ.image j) d → Function.Injective j →
    Pairwise (Function.onFun Disjoint j) →
    ∀ u : Spigot (w.v d), c.rank u.carrier = 1 →
      ∀ i,
      gain w c d X ≤
        ((w.square X (univ.image j) j).null c - c.rank (w.b.v X)) +
        (∑ m, gain w c d (X ∪ j m)) +
        (∑ e : Edge (Fin n), c.loss (w.gate (X ∪ j e.lo ∪ j e.hi) d u)) +
        Fintype.card (Bits d.G) *
          c.loss (w.emit (X ∪ d.A) (X ∪ d.A ∪ j i) {j i} (j i) false)

class Couple : Prop where
  coupling {N : Ac.{0}} [Tensor N] {F : Badges} {w : Weave N Badge} {c : Cost N} :
    Stock F c w → Coupling F w c

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
