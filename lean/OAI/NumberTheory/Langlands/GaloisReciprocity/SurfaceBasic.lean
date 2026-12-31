module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flag
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shot

/-!
# Pressure geometry: surface data

P8 §72. This file gives data only; for properties see the Prop interfaces.
We parametrize by a `Sky` (location background) and a `Static` rack
(clear cuts, varying functorially in a passive label).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-- Comparison through a lens. -/
structure Sight {S : Static} (X Y : Screen S) where
  screen : Screen S
  left : Beam X screen
  right : Beam Y screen

def Sight.flip {S : Static} {X Y : Screen S} (s : Sight X Y) : Sight Y X :=
  ⟨s.screen, s.right, s.left⟩

/-- The surface, slots, lenses and activation data, unverified.
All cuts in emitter orientation.
All flag distances and inner products in a screen use normalized units
(rank one or zero); for raw lengths multiply by slot mass or lens area.
Fees are in absolute units. -/
structure Surface (K : Sky) (S : Static) where
  /-- Surface cuts (generic product cuts). -/
  board : Screen S
  /-- Fees on the two axes; `.low`: y, `.high`: x. -/
  cost (s : Side) : Fee board
  /-- Predicates in a slot. -/
  slot (X : Shape K) : Screen S
  /-- Slot fee: edge-of-broad cost measured using the *other* ranking
  (for a low shape, `ξ + ν(X)μ`; for high, `ξ + μ(X)ν`).
  Dummy in case of an irregular slot. -/
  fee (X : Shape K) : Fee (slot X)
  /-- Single reduction. -/
  reduce (X : Shape K) : Beam board (slot X)
  /-- Local length density (`occ ≤ shape`, integrates to
  slot mass × rank with appropriate side). -/
  occ {X : Shape K} {A} : (slot X).Cut A → Profile K.G
  /-- Restriction to a prefix. Either ranking allowed on each slot. -/
  crop {Y X : Shape K} : Y.Starts X → Beam (slot X) (slot Y)
  /-- Include prefix cuts. -/
  into {Y X : Shape K} : Y.Starts X → ∀ {A}, (slot Y).Cut A → (slot X).Cut A
  /-- Lens: used only with both slots Short, valid Shot. -/
  lens (d : Shot) (X Y : Shape K) : Sight (slot X) (slot Y)
  /-- Response to activation by a slot cut: surface flag in [0,1].
  Used only on regular slots of positive mass. -/
  resp {X : Shape K} {A} : (slot X).Cut A → board.Flag A

namespace Surface

variable {K : Sky} {S : Static} (F : Surface K S)
variable {X Y : Shape K} {A : Alphabet}

/-- Restriction to a location mask. -/
def res (m : Y.Mask X) : Beam (F.slot X) (F.slot Y) :=
  F.crop m.starts

/-- Left input to the lens. -/
abbrev left (d : Shot) (X Y : Shape K) := (F.lens d X Y).left

/-- Right input to the lens. -/
abbrev right (d : Shot) (X Y : Shape K) := (F.lens d X Y).right

end Surface

end OAI.NumberTheory.Langlands.GaloisReciprocity
