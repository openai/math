module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Codec
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pressure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate

/-!
# Tile-frame input

`Texture` reading registers driving the frame recipe, and their calibration
on any bands in use via `Palette`. Laws of calibration are allowed to depend
on the recipe, in particular the time interval.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Real

variable {A : Alphabet} {D : Drum A} {L : Mill} {s : Side} {b : Band}

namespace Drum

/-- Entropy times squared temperature. -/
def level (D : Drum A) (X : Alphabet) : ℝ := D.amp ^ 2 * log (Nat.card X)

def f (D : Drum A) : ℝ := D.level D.body

def l (D : Drum A) : ℝ := D.level D.baseTier

variable (D) {S : Static} (C : Climate S)

/-- Unit reading. -/
def tag {X : Alphabet} (x : Port X D.body) : S.Flag A :=
  C.tag (x.trans D.mount) D.amp

/-- Reading the coarse letters. -/
def low : S.Flag A := D.tag C D.root

/-- Reading everything. -/
def full : S.Flag A := C.tag D.mount D.amp

/-- Full cooling. -/
def cold : S.Flag A := C.tag D.mount (-D.amp)

/-- Reading just the bonus letters. -/
def extra : S.Flag A := D.tag C (.right ..)

/-- Translate a response by `a` copies of full-word cooling. -/
def center {X : Screen S} (a : ℕ) (z : X.Flag A) : X.Flag A :=
  z + (X.play (D.cold C)).scale a

end Drum

/-- Extra slot reading (positive). -/
structure Stroke (L : Mill) (D : Drum A) (s : Side) (b : Band) where
  X : Alphabet
  pix : Pixel (b.shape L.D s)
  read : pix.pane → Port X D.body

namespace Stroke

variable (x : Stroke L D s b)

def tag (C : Climate L.S) (i : x.pix.pane) : L.S.Flag A :=
  D.tag C (x.read i)

def flag (C : Climate L.S) : (L.slot s b).Flag A :=
  x.pix.paint L.F (x.tag C)

/-- Packing condition on low extra slot. -/
def Kept : Prop :=
  ∀ i, ∃ (T : Alphabet) (t : Port T D.baseTier), Packed (x.read i) D.root t

end Stroke

/-- Frame input: readings indexed by a finite set `J` (modes). -/
structure Texture (L : Mill) (D : Drum A) (s : Side) (J : Type) where
  dummy : J
  X : Alphabet
  pix : (b : Band) → Pixel (b.shape L.D s)
  read : (b : Band) → J → (pix b).pane → Port X D.core

namespace Texture

variable {J : Type} (T : Texture L D s J)

/-- Reading without bonus. -/
def stroke (b : Band) (j : J) : Stroke L D s b where
  X := T.X
  pix := T.pix b
  read i := (T.read b j i).trans (.left ..)

/-- Whether to read the bonus too. -/
def Plus (j : J) : Prop := s = .low ∧ j ≠ T.dummy

open Classical in
/-- Static reading at a given pane. -/
def tag (C : Climate L.S) (b : Band) (j : J) (i : (T.pix b).pane) : L.S.Flag A :=
  (T.stroke b j).tag C i + if T.Plus j then D.extra C else 0

/-- Slot flag. Includes bonus when required; includes multiplier #modes. -/
def flag (C : Climate L.S) (b : Band) (j : J) : (L.slot s b).Flag A :=
  ((T.pix b).paint L.F (T.tag C b j)).scale (Nat.card J)

/-- Uniform unbonused sizes. -/
def Size : Prop := D.Size (Nat.card J) s T.X

end Texture

/-- Recipe parameters: bands, groups and mass. -/
structure Roster where
  groups : Type
  [fin : Fintype groups]
  [ne : Nonempty groups]
  m : ℝ
  band : groups × Bool → Band

attribute [instance] Roster.fin Roster.ne

abbrev Roster.row (r : Roster) := r.groups × Bool

variable {J : Type}

/-- Recipe of the frame inputs. -/
def Texture.recipe [Fintype J] [Nonempty J] (T : Texture L D s J) (C : Climate L.S)
    (r : Roster) : Recipe L A where
  side := s
  m := r.m
  groups := r.groups
  modes := J
  band := r.band
  x i := T.flag C (r.band i.1) i.2

/-- Recoding parameters for calibration. -/
structure Palette (D : Drum A) (s : Side) (J : Type) where
  panel : Panel
  colors : Type
  [fin : Fintype colors]
  [ne : Nonempty colors]
  recode : colors → D.tier s × panel.rear ≃ panel.cells J
  error : ℝ

namespace Palette

attribute [instance] fin ne

/-- Calibration: at every rotated tuple of labels, find one color (basis
recoding) and a code for each of the readings there. -/
def Calibrates (P : Palette D s J) (T : Texture L D s J) (b : Band) : Prop :=
  0 ≤ P.error ∧
    ∃ g : J → L.K.G, (∀ j, g j ∈ L.D.H) ∧
      ∀ (z : L.K.Z) (i : J → (T.pix b).pane), z.2 ∈ L.D.H →
        (∀ j, ((T.pix b).shape (i j)).thick (z * (1, g j)) ≠ 0) →
          ∃ c : P.colors, ∀ j,
            D.Code P.panel s j (P.recode c) (T.read b j (i j)) P.error

end Palette

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
