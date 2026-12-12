module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.PresentationMaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Frame
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle

/-!
# If taking even full-space comparison points

*Arithmetic estimates* H3c,d. The external reading can itself be represented by a
generator; tensoring with that makes sense even on the FULL space
(of all presentations, not just small). While we don't have full ×
full tensor, is there a Pythagoras formula when comparing two tensors
each with one full and one external factor? Here we prove there is,
so the swap/square/rectangle arguments work in this generality as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.TransverseComparison

open OAI.NumberTheory.Transcendence.Schanuel Circuit ShiftedLattice

variable {ι : Type} [OperatorBounds] {C : PriceSystem ι}

/-- Represented by generator. -/
def Fruit {Y : Safe C.mood} (y : StrictComponent C Y) : Prop :=
  ∃ g : BoundedGenerator C.mood Y.bulk Y, y.val = g.scroll.lat C

/-- Maps only intended for `Fruit` in second argument! -/
structure Rack (C : PriceSystem ι) where
  put {X Y : Safe C.mood} : StrictComponent C X → StrictComponent C Y → StrictComponent C (X ◇ Y)

/-- Tensor products when last factor is a `Fruit`. -/
structure Installed (r : Rack C) : Prop where
  pack {X Y} (x : StrictComponent C X) (y : StrictComponent C Y)
    (p : Scroll C.mood X.bulk X) (g : BoundedGenerator C.mood Y.bulk Y)
    (hx : x.val = p.lat C) (hy : y.val = g.scroll.lat C) :
    (r.put x y).val = (p.pack g.scroll).lat C
  iso (X) {Y} {y : StrictComponent C Y} (hy : Fruit y) :
    Isometry (fun x : StrictComponent C X => r.put x y)
  hall {X Y} (x : Hall C X) {y : Hall C Y} (hy : Fruit y.toStrictComponent) :
    r.put x.toStrictComponent y.toStrictComponent = (x ⊠ y).toStrictComponent

structure Garden (r : Rack C) : Prop extends Installed r where
  vertical {X Y} (x : StrictComponent C X) {a b : StrictComponent C Y} (ha : Fruit a) (hb : Fruit b) :
    dist (r.put x a) (r.put x b) ≤ dist a b
  put {X Y} {x : StrictComponent C X} {y : StrictComponent C Y} (hx : Fruit x) (hy : Fruit y) :
    Fruit (r.put x y)
  twist {X Y X'} (g : Twist X X') (h : g.Active C)
    (x : StrictComponent C X) {y : StrictComponent C Y} (hy : Fruit y) :
    ∃ k : (g.par (.ident Y)).Active C,
      (g.par (.ident Y)).act C k (r.put x y) = r.put (g.act C h x) y
  assoc {X Y Z} (x : StrictComponent C X) {y : StrictComponent C Y} {z : StrictComponent C Z}
    (hy : Fruit y) (hz : Fruit z) :
    AdmissibleGate.act C assocG (r.put (r.put x y) z) = r.put x (r.put y z)
  wake {X Y Z} (x : StrictComponent C X) {y : StrictComponent C Y} {z : StrictComponent C Z}
    (hy : Fruit y) (hz : Fruit z) :
    AdmissibleGate.act C wakeG (r.put (r.put x y) z) = r.put (r.put x z) y
  gate {X Y} (g : X ⇝ Y) : Isometry (AdmissibleGate.act C g : StrictComponent C X → _)

/-- Main result. -/
structure Harvest (r : Rack C) : Prop extends Garden r where
  pyth {X Y} (x y : StrictComponent C X) {a b : Hall C Y}
    (ha : Fruit a.toStrictComponent) (hb : Fruit b.toStrictComponent) (h : Balanced a b) :
    dist (r.put x a.toStrictComponent) (r.put y b.toStrictComponent) ^ 2 =
    dist x y ^ 2 + dist a b ^ 2
  screen (X) {Y} {p : ℝ → Hall C Y}
    (h : Rect.Straight p) (hp : ∀ t, 0 ≤ t → Fruit (p t).toStrictComponent) :
    ∃ s : Rect.Screen (StrictComponent C X) (StrictComponent C (X ◇ Y)),
      s.pt = (fun x (t : NNReal) => r.put x (p t).toStrictComponent) ∧ s.speed = dist (p 0) (p 1)

def Claim : Prop :=
  OperatorBounds ∧ ∀ [OperatorBounds] (ι : Type) (C : PriceSystem ι), ∃ r : Rack C, Harvest r

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.TransverseComparison
