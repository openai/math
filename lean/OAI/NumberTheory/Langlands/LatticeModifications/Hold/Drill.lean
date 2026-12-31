module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Rider.Ice
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Tunnel

/-!
Raw carrier criterion at all seedings on a width ray.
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

structure Drill (c : Rider x U m Y) (Z : Face) where
  stamp : Battery c.M
  bank : Battery c.M
  point : c.V → Batch c.M.N
  head (g) : Gate c (point g)
  link (g) : Tape c.M (point g) (g.box.mul (c.ice Z stamp).box)

variable {c : Rider x U m Y}

namespace Drill
variable (d : Drill c Z)

abbrev whole (g : c.V) := g.box.mul (c.ice Z d.stamp).box
abbrev carry {g h : c.V} (f : Shoot c.M g h) := f.tape.wr (c.ice Z d.stamp).box

def exit (g : c.V) : Gate c (d.whole g) :=
  (d.head g).via (d.link g)

structure Cast (g : c.V) (w : Qty) : Prop where
  grown : (yard x U m Z).Grown g
  years : ∀ᶠ i in U.f, g.year i = g.width
  width : g.width + c.y.width = w
  aux : g.aux = d.bank
  fits : (plank U c.p).ok (glow c.p (d.whole g))

structure Lands (g : c.V) (w : Qty) (mass : ℝ) : Prop where
  good : (d.head g).Good
  wave : ∃ i, Wave x U m Z (d.point g) w i mass ∧ i =ᶠ[U.f] g.year + c.y.year
  iso : (mealMap U c.p (d.link g)).IsIso

end Drill

namespace Post
variable (P : Post c)
structure Runs (d : Drill c P.Z) : Prop where
  cold : c.Cold P.Z d.stamp
  purse : Tendsto (fun i => (c.M.bench i).rank (d.bank i)) U.f (𝓝 P.mass)
  good : P.gate.Good
  wave : ∃ y, Wave x U m P.Z P.a P.width y P.mass
  lands {t : ℚ} {g} : 0 < t → d.Cast g (t•P.width) → d.Lands g (t•P.width) P.mass
  wins {w : Wager c P.Z P.width} {g} : w.wins P.gate → d.Cast g P.width → w.wins (d.head g)
  moves {s t : ℚ} {g h} :
    0 < s → 0 < t → d.Cast g (s•P.width) → d.Cast h (t•P.width) →
    ∀ f : (yard x U m P.Z).Arrow g h, (d.exit g).Moves (d.exit h) (d.carry f.shoot)

end Post

lemma Drill.Lands.away {d : Drill c Z} {g w a} (l : d.Lands g w a) :
    (d.exit g).Good := ⟨l.good.1, l.good.2.seq l.iso⟩

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
