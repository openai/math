module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Texture
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.ExposureAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepKit

/-!
# Real tile readings

Data used throughout the literal real-tile comparisons for the heights theorem.

* A **sheet** is a scalar tile. It carries a dyadic word with one cell
  on each of `r+1` axes; or equivalently the core, with coarse and fine
  tiers.
* A setup mounts a drum: core and bonus (for an extra negative reading),
  at a reference temperature.
* A setup produces `Stroke`s at a stage. Follow the Frobenius ray
  (`live`), or read in the dummy (zero coefficient) direction.
* Rotation averaging through the palette uses the `lowTex` and `highTex`
  textures.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

variable {M : Mission} {V A : Alphabet}

abbrev Axis (M : Mission) := Tile.Axis M.r

abbrev digit (b : ℕ) : Alphabet := .ofFinite (Digit b)

/-- Log-size of a dyadic letter. -/
def scale (b : ℕ) : ℝ := Real.log (Digit.N b)

/-- Use a bijection to read data, allowing overwrite. -/
def turn {X Y : Alphabet} (e : X ≃ Y) : Port Y X :=
  (⟨e.symm,trivial⟩ : Y.Gate X).port

structure Sheet (M : Mission) where
  /-- Coarse bits per axis. -/
  c : ℕ
  /-- Fine bits per axis. -/
  f : ℕ
  tile : Tile c f

namespace Sheet

open ArithmeticGeometry.Langlands

instance : Inhabited (Sheet M) := ⟨⟨0,0,⟨fun _ => 0⟩⟩⟩

variable (S : Sheet M)

abbrev Z := (digit S.c).prod (digit S.f)
abbrev Y : Alphabet := .ofFinite (Fin M.r → S.Z)
abbrev Word := S.Z.prod S.Y
abbrev C : Alphabet := .ofFinite (Tile.Tier M.r S.c)
abbrev F : Alphabet := .ofFinite (Tile.Tier M.r S.f)
abbrev Core := S.C.prod S.F
abbrev H := digit S.f
abbrev K := S.H.prod S.Y
abbrev Body (V : Alphabet) := S.Core.prod V

/-- Raw radix. -/
abbrev n : ℕ := 2 ^ (S.c + S.f)

abbrev grid := torus M.r S.n

def word : S.Core ≃ S.Word := Tile.tiers.symm

def rawY : S.Y ≃ S.grid :=
  Equiv.piCongrRight fun _ => Digit.merge _ _

def packV (V : Alphabet) : S.Body V ≃ S.Z.prod (V.prod S.grid) :=
  ((S.word.trans (Equiv.prodCongr (Equiv.refl _) S.rawY)).prodCongr (Equiv.refl _)).trans
    ((Equiv.prodAssoc ..).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..)))

/-- Low reading (positive texture; with full cooling, hides the coarse bit string in z). -/
def low (v : Fin M.r → ℝ) : Port S.K S.Core :=
  (Port.right _ _).trans (turn (Y := (digit S.c).prod S.K) (S.word.trans (S.tile.lowClear v)))

/-- High reading of one fine axis, after shear. -/
def high (v : Fin M.r → ℝ) : Port S.H S.Core :=
  ((Port.right _ _).trans (.left ..)).trans
    (turn (Y := S.Word) (S.word.trans (S.tile.highClear v)))

/-- Extra reading; with full cooling, hides the bonus axis. -/
def probe (u : V → ℝ) (v : Fin M.r → ℝ) : Port S.Word (S.Body V) :=
  (Port.left _ _).trans (turn (Y := S.Word.prod V)
    ((S.word.prodCongr (Equiv.refl _)).trans (Tile.probePerm v u)))

/-- A good sheet for a box at given precision (fine depth).
`k` has room to pay constant factors. -/
structure Valid (k : ℝ) (B : Pack.Box ℝ) (prec : ℝ) : Prop where
  box : B.Valid
  coarse : B.m ≤ scale S.c ∧ scale S.c ≤ B.m + 1
  fine : prec ≤ Real.log S.n ∧ Real.log S.n ≤ prec + 1
  depth : B.m ≤ prec
  exposure : ∃ C', 0 ≤ C' ∧ 2*C'+2 ≤ k ∧ Tile.Exposure M.r C' S.tile B prec

end Sheet

/-- Mount a drum at a reference temperature. -/
structure Setup (S : Sheet M) (V A : Alphabet) where
  amp : ℝ
  mount : Port (S.Body V) A

/-- Either follow the direction or use the dummy direction. -/
def way (L : Stage M) (d : ℕ) (s : Side) (b : Band) (live : Bool) (i : L.pane s b) :
    Fin M.r → ℝ := if live then L.dir s b d i else 0

namespace Setup

variable {S : Sheet M} (a : Setup S V A)

/-- The mounted drum. -/
def D : Drum A where
  coarse := S.C
  fine := S.F
  bonus := V
  amp := a.amp
  mount := a.mount

/-- Level of bonus tier. -/
def prize : ℝ := a.D.level V

/-- Port to bonus and grid coordinates. -/
def input : Port (V.prod S.grid) A :=
  (Port.right _ _).trans ((turn (Y := S.Z.prod (V.prod S.grid)) (S.packV V)).trans a.mount)

variable (L : Stage M) (d : ℕ)

def low (b : Band) (live : Bool) : Stroke L.toMill a.D .low b where
  X := S.K
  pix := L.pix .low b
  read i := (S.low (way L d .low b live i)).trans (.left ..)

def high (b : Band) (live : Bool) : Stroke L.toMill a.D .high b where
  X := S.H
  pix := L.pix .high b
  read i := (S.high (way L d .high b live i)).trans (.left ..)

def probe (b : Band) (u : V → ℝ) : Stroke L.toMill a.D .low b where
  X := S.Word
  pix := L.pix .low b
  read i := S.probe u (L.dir .low b d i)

def lowTex : Texture L.toMill a.D .low (Axis M) where
  dummy := none
  X := S.K
  pix := L.pix .low
  read b j i := S.low (way L d .low b j.isSome i)

def highTex : Texture L.toMill a.D .high (Axis M) where
  dummy := none
  X := S.H
  pix := L.pix .high
  read b j i := S.high (way L d .high b j.isSome i)

/-- Negative literal probe. -/
def probeCold (b : Band) (u : V → ℝ) : (L.slot .low b).Flag A :=
  (a.probe L d b u).flag L.C + (L.slot .low b).play (a.D.cold L.C)

@[simp] theorem lowTex_stroke (b : Band) (j : Axis M) :
    (a.lowTex L d).stroke b j = a.low L d b j.isSome := rfl

@[simp] theorem highTex_stroke (b : Band) (j : Axis M) :
    (a.highTex L d).stroke b j = a.high L d b j.isSome := rfl

end Setup

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
