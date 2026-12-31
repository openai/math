module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Rectangle
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flavor
public import OAI.NumberTheory.Langlands.ULPlan.TotalSub

/-!
# Garnish and rectangular peel

Two situations giving compatibility of peel and elementary
charges: slicing one mixed word; product of two swarms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
open PIT Supply
open scoped Ac

variable {I : Type} {M : Machine I}

/-- Whisker a word-level charge onto a singleton packet. -/
def garnish (p : Lamps M) (A : I → Tokens) (u : ∀ i, (p i).Cut (M.V i (A i)))
    (E : Battery M) : Sides p (.word A E) :=
  fun i => ((p i).eval.map
    ((tBraid _ _).hom ≫ₐ M.into i (Batch.word A E i) ())).push ((p i).wr (u i) (E i))

/-- Whisker a word-level charge on A across B to C. -/
def gravitate (p : Lamps M) (A B C : I → Tokens)
    (u : ∀ i, (p i).Cut (M.V i (A i))) : ∀ i, (p i).Cut (M.V i (C i)) :=
  fun i => ((p i).eval.map ((M.book i).mul (A i) (B i) (C i))).push ((p i).wr (u i) _)

variable [Serre.Available.{0}]

abbrev morsel (U : UFrame I) (p : Lamps M) {a : Batch M.N} (X : Sides p a) :
    Sb (meal U p a) :=
  (plank U p).totalSub (glow p a) X

def GarnishLaw (s : Station I) (p : Lamps M) (S T : Finset ℕ) : Prop :=
  ∀ {x C F}, Tandem s p S T x (.word C F) →
    let A := Slots.words C S
    let B := Slots.words C T
    ∀ (u : ∀ i, (p i).Cut (M.V i (A i))) (r : Portion s.U p),
      (∀ E : Battery M, HasRoom s.U p (.word A E) →
        morsel s.U p (garnish p A u E) = r (x.onSlots S) (.word A E)) →
      morsel s.U p (garnish p C (gravitate p A B C u) F) = r.peel S x (.word C F)

def PeelRect (s : Station I) (p : Lamps M) (S T : Finset ℕ) : Prop :=
  ∀ {x y a b}, Swarm (s.onSlots S) x a → Swarm (s.onSlots T) y b →
    ∀ (X : Sides p a) (Y : Sides p b)
      (r t : Portion s.U p)
      {u v}, Flavor (s.onSlots S) r x u → Flavor (s.onSlots T) t y v →
      morsel s.U p X = r x a → morsel s.U p Y = t y b →
        morsel s.U p (rect p a b X Y) =
          r.peel S (x+y) (a.mul b) ⊔ t.peel T (x+y) (a.mul b)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
