module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind

/-!
# Anchor condition

An engine condition. Kites fly and exact zero fees clear at baseline.
Moreover, for plates in use, arbitrary tapes preserve, kite arrows lift,
and insertion of an exact-zero fee detects as well as preserves the cut.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} (s : Station I)

/-- Zero actual-width mint. -/
structure Credit {Y} (g : Coins M Y) : Prop where
  allowed : Allowed s.U s.K s.F Y
  spare : RoleSpare s.U Y
  zero : ∀ᶠ i in s.U.f, (Y i).width = 0
  mint : ∀ᶠ i in s.U.f, Mint M i (Y i) (g i)

/-- Credit clearance on a plate in marked tests. -/
def Covered {p : Lamps M} (x : Qty) (P : Plate p) {Y} (g : Coins M Y) :=
  ∀ A m, Mark s x A m → RoleSpare s.U A → Fits s A m Y →
    let B := fun i => A i ∪ Y i
    ∀ r t, Auth s A r → Auth s B t →
      Ble s p m
        (fun i => P.signed i (B i) (t i))
        (fun i => ((p i).eye.map (put M i (A i) (Y i) (B i) (g i))).push
          (P.signed i (A i) (r i)))

structure Anchor (p : Lamps M) (B : Kite.Provider M) : Prop extends s.Adjusted where
  full : ∀ i, (p i).Full
  flies : Kite.Flies s p B
  clears {Y} (g : Coins M Y) : Credit s g → Vacant s p g

structure Protected {p : Lamps M} (B : Kite.Provider M) (x : Qty) (P : Plate p) : Prop where
  tight : Tight s x x P P
  lifts : Kite.Lifts s B x P
  covers {Y} (g : Coins M Y) : Credit s g → Covered s x P g

variable {D ι : Type} [AddCommGroup D] {p : Lamps M}

/-- Same as stretch, with direct tightness. -/
def Duplex.Holds (d : Duplex p D) :=
  ∀ x a, d.zone x a → ∀ y, s.F.White y → x ≤ y →
    d.zone y a ∧ ∀ c, Tight s x y (d.cut a c) (d.cut a c)

/-- Payment-compatible ward. -/
structure Ward (d : Duplex p D) (h : Heading D ι) (B : Kite.Provider M) :
    Prop extends Anchor s p B where
  rates : d.Rates s h
  protect {x a} : d.zone x a → ∀ c, Protected s B x (d.cut a c)
  holds : d.Holds s

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
