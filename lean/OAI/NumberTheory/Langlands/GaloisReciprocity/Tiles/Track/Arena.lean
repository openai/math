module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.CornerAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stops.Placements

/-!
# Test-frame landscape

Common interface to the three transfers. An arena specifies stops,
a target displacement, the range allowed for reel placement, and
two good-prime predicates (ordinary comparisons, and for testing
the special left input).

A kit fills in the reels and special inputs, on a mill.
Crossing hypotheses at arbitrary places within range, when the
relevant predicate pays for all but a rare set.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track

open Analysis.Langlands
open Logic.Langlands.Pulse

structure Arena extends Stops where
  z : ℝ
  span : ℝ
  near : Nat.Primes → Prop
  small : Nat.Primes → Prop

namespace Arena

abbrev start (o : Arena) := o.left o.z

/-- Visitable low bands. -/
def Base (o : Arena) (b : Band) : Prop :=
  ∃ t, |t| ≤ o.span ∧ b = o.low t

/-- Visitable high bands. -/
def Top (o : Arena) (b : Band) : Prop :=
  (∃ t, |t| ≤ o.span ∧ b = o.high t) ∨ b = o.shim

end Arena

structure Kit (o : Arena) (L : Mill) {A : Alphabet} (D : Drum A) (J : Type) where
  R : Band → Reel L D .low J
  S : Band → Reel L D .high J
  R_band (b) : (R b).band = b
  S_band (b) : (S b).band = b
  x : Stroke L D .low o.start
  y : Stroke L D .high o.right

variable [Scope] [Clock]
variable {o : ∀ [Tick], Arena} {L : ∀ [Tick], Mill}

structure Jump (o : ∀ [Tick], Arena) (L : ∀ [Tick], Mill)
    (b c : ∀ [Tick], Band) : Prop where
  base : Often (o.Base b)
  top : Often (o.Top c)
  route : Route L .low b c (fun p => Often (o.near p))

/-- Pier from the final base b to shim; from the start to first top c. -/
structure Pier (o : ∀ [Tick], Arena) (L : ∀ [Tick], Mill)
    (b c : ∀ [Tick], Band) : Prop where
  behind : Jump o L b o.shim
  first : Often (o.Top c)
  up : Route L .low b o.right (fun p => Often (o.near p))
  down : Route L .high c o.start (fun p => Often (o.small p))

structure Aim (o : ∀ [Tick], Arena) (L : ∀ [Tick], Mill)
    (d : ∀ [Tick], Shot) : Prop where
  loaded : Stops.Loaded o.toStops
  gap : Often (0 ≤ o.z)
  side : Often (d.start = .low)
  shot : Often (d.Valid L.K)
  district : Often ((L.K.frob d.p) ^ d.j ∈ L.D.H)
  eq : Often (o.z = delay d)

variable (C : ∀ [Tick], Climate L.S) {A : ∀ [Tick], Alphabet}
  {D : ∀ [Tick], Drum A} {J : Type} [Fintype J] [Nonempty J]
  (Q : ∀ [Tick], Kit o L D J)

/-- Ready at cost ε. -/
structure Stock (ε : HR) : Prop where
  works : Often L.Works
  climate : Often C.Valid
  drum : Drum.Good D
  error : 0 ≤ ε
  low {b : ∀ [Tick], Band} (hb : Often (o.Base b)) : Reel.Framed C (Q.R b) ε
  high {c : ∀ [Tick], Band} (hc : Often (o.Top c)) : Reel.Framed C (Q.S c) ε
  left : Stroke.Lit C Q.x
  kept : Often Q.x.Kept
  right : Stroke.Lit C Q.y
  cross {b c : ∀ [Tick], Band} (e : Jump o L b c) :
    Reel.Cross C (Q.R b) (Q.S c) (.refl A) (.refl A) ε
  up {b : ∀ [Tick], Band} (hb : Often (o.Base b))
      (e : Route L .low b o.right (fun p => Often (o.near p))) :
    Reel.Up C (Q.R b) Q.y ε
  down {c : ∀ [Tick], Band} (hc : Often (o.Top c))
      (e : Route L .high c o.start (fun p => Often (o.small p))) :
    Reel.Down C (Q.S c) Q.x ε

structure Fine (D : ∀ [Tick], Drum A) (κ ε : HR) : Prop where
  size : Moderate κ (ink D.f)
  fee : Negligible κ ε

/-- Transfer landing. -/
def Passes (d : ∀ [Tick], Shot) (κ : HR) : Prop :=
  ∃ δ : HR, Negligible κ δ ∧
    ink Q.y.level - δ ≤ ink (hit d (Q.x.flag C) (Q.y.flag C))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
