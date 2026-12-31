module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Notch

/-!
Tunnel: raw carrier criterion for post payment.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}
variable [Serre.Available.{0}]

variable (c : Rider x U m Y)

structure Gate (a : Batch c.M.N) where
  seat : c.V
  route : Mor (c.val seat) (meal U c.p a)

variable {c}
section
variable {a b : Batch c.M.N}

def Gate.Good (g : Gate c a) := c.Here g.seat ∧ g.route.IsIso

def Gate.via (g : Gate c a) (f : Tape c.M a b) : Gate c b :=
  ⟨g.seat, g.route ≫ₐ mealMap U c.p f⟩

def Gate.Moves (g : Gate c a) (h : Gate c b) (f : Tape c.M a b) : Prop :=
  ∃ j : c.hedge.Arrow g.seat h.seat,
    c.map j.shoot ≫ₐ h.route = g.route ≫ₐ mealMap U c.p f

end

structure Wager (c : Rider x U m Y) (Z : Face) (w : Qty) where
  wins {a} : Gate c a → Prop
  step {a b i j l} {g : Gate c a} {h : Gate c b} :
    g.Good → h.Good →
    Wave x U m Z a w i l → Wave x U m Z b w j l →
    (∀ᶠ t in U.f, i t ≤ j t) →
    ∀ (f : Tape c.M a b), (mealMap U c.p f).IsIso →
      ∀ k : c.hedge.Arrow g.seat h.seat, c.Vacuum k.shoot →
        c.map k.shoot ≫ₐ h.route = g.route ≫ₐ mealMap U c.p f → (wins g ↔ wins h)
  via {a b i j l} {g : Gate c a} :
    Wave x U m Z a w i l → Wave x U m Z b w j l →
    (∀ᶠ t in U.f, i t ≤ j t) →
    ∀ (f : Tape c.M a b), (mealMap U c.p f).IsIso →
    wins g → wins (g.via f)

namespace Post
variable (P : Post c)

def gate : Gate c P.a := ⟨P.seat, P.route⟩

structure Pack where
  frozen : Grain c.M.N
  bank : Battery c.M

abbrev farm (k : Pack (c := c)) (t : ℚ) : Farm c.M where
  st := P.st
  p := c.p
  x := P.width
  c := (1 - t) • P.width
  frozen := k.frozen
  mark := m.mark P.Z
  roles := x.scenery.rolesSeed
  region := x.scenery.regionSeed
  P := k.bank
  h := P.mass

structure Tunnel : Prop where
  good : P.gate.Good
  swell : ∃ y, Wave x U m P.Z P.a P.width y P.mass
  dig (t : ℚ) (tiny : 0 < t) (small : t < 1) :
    ∃ k : Pack (c := c),
      let b := P.farm k t
      Notch b ∧
      ∀ w : Wager c P.Z P.width, w.wins P.gate →
      ∀ g, b.Seed g b.x →
      ∃ h : Gate c (b.whole g), h.Good ∧ w.wins h ∧
      ∀ v, b.Seed v b.c → ∀ f : b.hedge.Arrow v g,
        ∃ j : Gate c (b.whole v), j.Good ∧ j.Moves h (b.carry f.shoot)

end Post
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
