module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.MetricComponents
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.PresentationMaps

/-!
# Identification: action, tensor product, simultaneous geodesics

*Arithmetic estimates* B5 and *p-adic Schanuel* 7.2 (edge of 7.2: product, including L3955).
Tensoring notation rightmost factor fixed; for a generator it
makes sense even on full presentations, and gives an isometric
map even on the whole StrictComponent when the generator is in component.

As for Space, imports setup including many effects under global
premises; supplying them within the theorem.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
open OAI.NumberTheory.Transcendence.Schanuel
open ShiftedLattice Presentation Circuit

namespace Joint

variable {ι : Type} [OperatorBounds] (C : PriceSystem ι)

structure Change (X Y : Safe C.mood) (g : Twist X Y) : Prop where
  /-- No change of scale: just ordinary push. -/
  formula (x : Ground C X) :
    g.move C x = ((g.bulk_eq ▸ x : AmbientLattice C Y.bulk (onFrame X))).push _ g.mat g.surj

  ident (x : Ground C X) : (Twist.ident X).move C x = x
  seq {Z} (g' : Twist Y Z) (x) :
    (g.seq g').move C x = g'.move C (g.move C x)
  inverse :
    Function.LeftInverse (g.inv.move C) (g.move C) ∧ Function.RightInverse (g.inv.move C) (g.move C)
  valid (σ : Kind) (x) : (g.move C x).Valid σ ↔ x.Valid σ
  order (x y) : g.move C x ≤ g.move C y ↔ x ≤ y
  shifts (x r) : g.move C (shift x r) = shift (g.move C x) r
  calls (x y) : call (g.move C x) (g.move C y) = call x y
  vols (x y) : vol (g.move C x) - vol (g.move C y) = vol x - vol y
  same (x y) : Same (g.move C x) (g.move C y) ↔ Same x y

  maps_component : g.Active C ↔ ∀ x, Same (zeroPt C X) x → Same (zeroPt C Y) (g.move C x)
  act (h : g.Active C) (σ : Kind) :
    g.inv.Active C ∧
    (∀ x : Zone σ C X, (g.act C h x).val = g.move C x.val) ∧
    Isometry (g.act (σ := σ) C h) ∧
    Function.Surjective (g.act (σ := σ) C h)

structure System : Prop where
  coherent : Coherent (Safe C.mood)
  /-- Metric and volume/lattice compatibility. -/
  market : LatticeAction (Hall C)
  rig : IsometricGates (Hall C)
  anchor (X : Safe C.mood) : basePt X = hallO C X
  run_act {X Y : Safe C.mood} (g : X ⇝ Y) :
    ∃ h : g.twist.Active C, ∀ x : Hall C X, run g x = g.twist.act C h x
  active_prod {X Y X' Y' : Safe C.mood}
      (g : Twist X Y) (g' : Twist X' Y') (h : g.Active C) (h' : g'.Active C) :
    ∃ hp : (g.par g').Active C,
      ∀ (x : Hall C X) (y : Hall C X'),
        (g.par g').act C hp (x ⊠ y) = g.act C h x ⊠ g'.act C h' y

structure Product (X Y : Safe C.mood) : Prop where
  /-- Formula on good presentations. -/
  good (p : Scroll C.mood X.bulk X) (q : Scroll C.mood Y.bulk Y)
      (hp : p.Good) (hq : q.Good) (x : Hall C X) (y : Hall C Y)
      (hx : x.val = p.lat C) (hy : y.val = q.lat C) :
    (p.pack q).Good ∧
    (x ⊠ y).val = (p.pack q).lat C

  /-- In particular the bounded pre-completion locus is respected. -/
  bounded (x : Hall C X) (y : Hall C Y) :
    HallSpace.Initial .good C X x.val → HallSpace.Initial .good C Y y.val →
      HallSpace.Initial .good C (X ◇ Y) (x ⊠ y).val

  actual (p : BoundedGenerator C.mood X.bulk X) (q : BoundedGenerator C.mood Y.bulk Y)
      (x : Hall C X) (y : Hall C Y)
      (hx : x.val = p.scroll.lat C) (hy : y.val = q.scroll.lat C) :
    (x ⊠ y).val = (p.pack q).scroll.lat C

  left (x x' : Hall C X) (y : Hall C Y) :
    dist (x ⊠ y) (x' ⊠ y) = dist x x' ∧
    call (x ⊠ y) (x' ⊠ y) = call x x' ∧
    relative (x ⊠ y) (x' ⊠ y) = relative x x'
  right (x : Hall C X) (y y' : Hall C Y) :
    dist (x ⊠ y) (x ⊠ y') = dist y y' ∧
    call (x ⊠ y) (x ⊠ y') = call y y' ∧
    relative (x ⊠ y) (x ⊠ y') = relative y y' ∧
    x ⊠ (y ⊔ y') = (x ⊠ y) ⊔ (x ⊠ y') ∧
    x ⊠ (y ⊓ y') = (x ⊠ y) ⊓ (x ⊠ y') ∧
    (∀ r, x ⊠ shift y r = shift (x ⊠ y) r)
  continuous : Continuous (fun (z : Hall C X × Hall C Y) => z.1 ⊠ z.2)

  simultaneous (x x' : Hall C X) (y y' : Hall C Y) (t) :
    CAT.chord x x' t ⊠ CAT.chord y y' t = CAT.chord (x ⊠ y) (x' ⊠ y') t
  opposite (x : Hall C X) (y : Hall C Y) (r : ℝ) :
    shift x r ⊠ shift y (-r) = x ⊠ y

/-- Tensoring even full presentations with a generator. -/
structure TensorBy (X Y : Safe C.mood) (g : BoundedGenerator C.mood Y.bulk Y) : Prop where
  calls (p q : Scroll C.mood X.bulk X) :
    call ((p.pack g.scroll).lat C) ((q.pack g.scroll).lat C) =
      call (p.lat C) (q.lat C)

  actual (p : BoundedGenerator C.mood X.bulk X) :
    (p.pack g).scroll.lat C = (p.scroll.pack g.scroll).lat C

  extend (hg : Same (zeroPt C Y) (g.scroll.lat C)) :
    ∃ f : StrictComponent C X → StrictComponent C (X ◇ Y),
      Isometry f ∧
      (∀ x y, relative (f x) (f y) = relative x y) ∧
      (∀ x (p : Scroll C.mood X.bulk X), x.val = p.lat C →
        (f x).val = (p.pack g.scroll).lat C) ∧
      ∀ (x : Hall C X) (y : Hall C Y), y.val = g.scroll.lat C →
        f x.toStrictComponent = (x ⊠ y).toStrictComponent

end Joint

open Joint

def JointClaim : Prop :=
  OperatorBounds ∧ ∀ [OperatorBounds] (ι : Type) (C : PriceSystem ι),
    System C ∧
    (∀ X Y g, Change C X Y g) ∧
    (∀ X Y, Product C X Y) ∧
    (∀ X Y g, TensorBy C X Y g)

end OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
