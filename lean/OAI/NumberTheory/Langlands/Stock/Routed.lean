module

public import OAI.NumberTheory.Langlands.Stock.Exterior
public import OAI.NumberTheory.Langlands.Stock.Router

/-!
From rerouting moves indexed by countably infinite injections, respecting
composition and disjointness, we obtain grade exterior placements.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stock

open Fock

variable {S : Store} (f : (ℕ ↪ ℕ) → S.Move)
  (comp : ∀ g h, f (g.trans h) = f h * f g)
  (disj : ∀ (g h : ℕ ↪ ℕ), Disjoint (Set.range g) (Set.range h) →
    Disjoint (S.act (f g) ⊤) (S.act (f h) ⊤))

namespace Routed

open Router

include disj in
def tag {a b c : Grade} (p : PCut a b c) : Tandem S :=
  ⟨f (incl p.fst p.toCut.left), f (incl p.snd p.toCut.right),
    disj _ _ (Router.disjoint _ _ _ _ p.disjoint)⟩

include comp in
private theorem diamond {a b c ab bc abc} (p : PCut a b ab) (q : PCut ab c abc)
    (r : PCut b c bc) (s : PCut a bc abc) :
    (tag f disj p).Diamond (tag f disj q) (tag f disj r) (tag f disj s) := by
  constructor <;> simp only [tag, ← comp, Router.trans]

private theorem pair_eq (i j : ℕ) :
    tag f disj (Lane.pcut i j) = tag f disj (Lane.pcut 0 0) := by
  apply Tandem.ext
  · unfold tag; dsimp
    apply congrArg f
    ext n
    exact (incl_left i j n).trans (incl_left 0 0 n).symm
  · unfold tag; dsimp
    apply congrArg f
    ext n
    exact (incl_right i j n).trans (incl_right 0 0 n).symm

end Routed

def routed : Exterior S where
  tag := Routed.tag f disj
  pair := Routed.tag f disj (Lane.pcut 0 0)
  pair_eq := Routed.pair_eq f disj
  flip _ := rfl
  diamond := Routed.diamond f comp disj

end OAI.NumberTheory.Langlands.Stock
