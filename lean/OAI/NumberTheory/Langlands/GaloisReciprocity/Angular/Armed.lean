module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mesh
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepKit

/-!
# Square-grid winding supply for Chamber

A fee statement for heat tags on a row/column reading on a real grid,
addressed by directions α/β. As for Tiles, we ask only for cheap
approximation (and allow an extra passive factor).

Here as elsewhere, the alphabet `spool` means a fresh passive factor; the
term is unrelated to any arithmetic `Spool` structure.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open Real Tiles

variable {K : Sky} {S : Static} (F : Surface K S) (C : Climate S)
variable {r n : ℕ}

/-- Time width at least `exp (-T)`, and start time and log thickness at most
`T` in absolute value. -/
structure FitsBox (T : ℝ) (b : Pitch.Box) : Prop where
  time : |b.band.lo| ≤ T
  width : exp (-T) ≤ b.band.len
  age : |log b.age| ≤ T

def price (k : ℕ) (R : ℝ) (b : Pitch.Box) : ℝ :=
  b.mass * b.age * b.band.lower * ((1+R) / b.band.len)^k

namespace Square

abbrev circle (n : ℕ) [NeZero n] : Alphabet := .ofFinite (ZMod n)

abbrev both (r n : ℕ) [NeZero n] : Alphabet := (circle n).prod (torus r n)

/-- Horizontal shift, controlled by y. -/
def along (a : Fin r → ℝ) (y : Fin r → ZMod n) : ZMod n :=
  (⌊a ⬝ᵥ fun j => ((y j).val : ℝ)⌋ : ℤ)

/-- Vertical shift, controlled by z. -/
def across (a : Fin r → ℝ) (z : ZMod n) (j : Fin r) : ZMod n :=
  (⌊a j * z.val⌋ : ℤ)

variable (n) [NeZero n]

def row (a : Fin r → ℝ) : Port (circle n) (both r n) where
  get x := (x.1 : ZMod n) + along a x.2
  put x z := ((z : ZMod n) - along a x.2, x.2)
  get_put := by simp
  put_get := by simp
  put_put := by intros; rfl

def col (a : Fin r → ℝ) : Port (torus r n) (both r n) where
  get x := (x.2 : Fin r → ZMod n) + across a x.1
  put x y := (x.1, (y : Fin r → ZMod n) - across a x.1)
  get_put := by simp
  put_get := by simp
  put_put := by intros; rfl

/-- Cheap approximation for any fitted box, either ranking, for pixel-
dependent readings with direction sampling α at high precision. -/
def Cheap (α : K.Z → Fin r → ℝ) (k : ℕ) (T : ℝ)
    (spool : Alphabet) {A : Alphabet}
    (read : (Fin r → ℝ) → Port A (both r n)) : Prop :=
  ∀ (b : Pitch.Box), FitsBox T b → ∀ (s : Side) (p : Pixel (Pitch.box K s b))
    (a : p.pane → Fin r → ℝ),
    (∀ i z, (p.shape i).thick z ≠ 0 → ∀ j, |a i j - α z j| ≤ 1/(n:ℝ)^3) →
    ∀ R ∈ Set.Icc 1 (exp T),
      let X := Pitch.box K s b
      let tag := p.paint F fun i => C.tag (read (a i)) (1/√(log n))
      ∃ y : (F.slot X).Flag ((both r n).prod spool), y.InRange (-R) R ∧
        (F.fee X).toll R y ≤ ↑(price k R b) ∧
        dist ((F.slot X).run (.left _ spool) tag) y ≤ k * (√(T / log n) + R⁻¹)

end Square

/-- Both windings, for common extra factor. -/
def Armed (α β : K.Z → Fin r → ℝ) (k : ℕ) (T : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n], k*T ≤ log n → log n ≤ exp T →
    ∃ spool : Alphabet,
      Square.Cheap F C n α k T spool (Square.row n) ∧
      Square.Cheap F C n β k T spool (Square.col n)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
