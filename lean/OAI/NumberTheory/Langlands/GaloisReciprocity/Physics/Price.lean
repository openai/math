module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Pivot
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene

/-!
# Prices of pivots

Active flag on a screen or scene. Adjoin fresh passive state(s),
take negative pairing with the pivot tag, add back the plain passive pairing.
All in normalized temperature units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open Fwd EN

/-- State is product of the indicated port state with some spectator. -/
def SplitOff {G : EN.Geo finiteKit} {A B : Alphabet} (p : Port A B)
    (x : State G A) (y : State G B) : Prop :=
  ∃ (D : Alphabet) (z : State G D) (g : (A.prod D).Gate B),
    (Port.left A D).trans g.port = p ∧ push g (x ⊗ₑ z) = y

variable {S : Static}

/-- Passive state in temperature units. -/
def gas (W : Type) (C : Climate S) {A : Alphabet} (x : State C.G A) : S.Flag A :=
  (C.embed x).scale (temp W)

/-- Plain pairing, subtracted off when defining prices. -/
def plain (W : Type) (C : Climate S) {A : Alphabet} (b : Ori) (x : State C.G A) : ℝ :=
  (gas W C x).pair (C.thermal A (pole W b))

variable (C : Climate S) {W : Type} [Finite W] [CommRing W]
variable {υ ι : Type} [Fintype υ] [Fintype ι] {A : Alphabet}
variable (p : Port (GroupLab W υ) A) (b : Ori)

/-- Pivot price. -/
def price (X : Screen S) (y : X.Flag A) (x : State C.G (WordLab W)) (r : υ → W) : ℝ :=
  -(X.adjoin y (gas W C x)).pair (X.play (pivot C p b r)) + X.rank * plain W C b x

/-- Stack pivot price. -/
def stackPrice (X : Screen S) (y : X.Flag A) (x : State C.G (GroupLab W ι))
    (r : ι → υ → W) : ℝ :=
  -(X.adjoin y (gas W C x)).pair (X.play (stack C p b r)) + X.rank * plain W C b x

open Pitch

variable {κ : Type} [Fintype κ]

/-- Pivot price on a scene. -/
def ask (T : Stage S κ A) (x : State C.G (WordLab W)) (r : κ → υ → W) : ℝ :=
  T.cost (gas W C x) (pivot C p b ∘ r) + T.rank * plain W C b x

/-- Stack pivot price on a scene. -/
def stackAsk (T : Stage S κ A) (x : State C.G (GroupLab W ι)) (r : κ → ι → υ → W) : ℝ :=
  T.cost (gas W C x) (stack C p b ∘ r) + T.rank * plain W C b x

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics
