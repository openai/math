module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Liquid
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Crop

/-!
# Final glaze

The form of final outputs used by calibration. There is a fixed good
matrix U per side. The k-th tag contributes a stroke

  projected Frobenius power (attached shift) * U * action(on g),

then on the right the column is multiplied by the corresponding digit
factor.

Here, simplification for the zero-th tag when projecting to a
coinvariant pane: get a plain mixed mask vector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open OpMat PageMatrix

variable {R : Type} [Ring R] {r : Run} {M : ℕ → Type}

structure Glaze (p : Postal r.kit M R) where
  l (b : Bool) : Liquid p b
  U (b) : BoxMat r.C.d (l b).A
  good (b) : (l b).Good (U b)
  prefix_eq (x) :
    p.fringe * (l false).ev x * p.fringe = p.fringe * (l false).ev x

namespace Glaze

variable {p : Postal r.kit M R} (z : Glaze p)

local notation "ι" => inc (R := R)
local notation "π" => prj (R := R)

def chord (g : r.Face M) (k : r.C.Tags) (b : Bool) : Matrix r.C.Ax Unit R :=
  (z.l b).stroke ((z.l b).jump k * z.U b * (z.l b).act g) * knob (p.cap k b)

def song (g : r.Face M) : Matrix r.C.Out r.C.Tags R :=
  Matrix.of fun i k => z.chord g k i.1 i.2 ()

theorem song_cell (g k b) :
    π (r.C.out b) * (z.song g * ι (cell k)) = z.chord g k b := by
  ext
  rw [prj_mul, Matrix.submatrix_apply, mul_inc_cell]
  rfl

def L (b) := (z.l b).mixer (z.U b)

theorem L_unit (b) : IsUnit (z.L b) :=
  (z.l b).mixer_unit _ (z.good b).unit

theorem L_plain (b) : Plain p.proj (z.L b) :=
  (z.l b).mixer_plain _ (z.good b).plain

/-- Zero chord is mixer output, co projection, digit factor. -/
theorem chord_zero (g b) :
    z.chord g 0 b =
      pane (r.P.sheet b).co (1 : R) *
        (z.l b).stroke (z.U b * (z.l b).act g) * knob (p.cap 0 b) := by
  rw [chord, (z.l b).jump_zero, Liquid.stroke_panel, map_one, Matrix.one_mul,
    Matrix.mul_assoc (proj _)]

variable {b : Bool} {s : Finset (Fin r.C.d)}

/-- Projection to any coinvariant rows, if first side suffix only,
lets us remove `cap` on the input. -/
theorem chord_zero_panel (g) (hs : s ⊆ (r.P.sheet b).co)
    (hon : b = false ∨ r.c.rank = true) :
    pane s p.fringe * z.chord g 0 b =
      pane s p.fringe * (z.L b * p.motif (r.pose b g)) := by
  rw [L, ← Liquid.stroke_mix, chord_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (pane_sub hs (SubIdem.one p.fringe_idem)).mul]
  rcases hon with h | hr
  · subst b
    rw [p.cap_zero]
    exact suffix_pane_flat _ z.prefix_eq _ _
  · rw [p.cap_rank hr, map_one, Matrix.mul_one]

theorem tap_zero (g) (hs : s ⊆ (r.P.sheet b).co)
    (hon : b = false ∨ r.c.rank = true) :
    box (r.C.out b) (pane s p.fringe) * z.song g * p.noteCol (r.tapNote M 0) =
      ι (r.C.out b) * (pane s p.fringe * z.L b * p.motif (r.pose b g)) := by
  rw [p.noteCol_tap, Matrix.mul_assoc, box_eq, Matrix.mul_assoc, z.song_cell,
    Matrix.mul_assoc, z.chord_zero_panel g hs hon, Matrix.mul_assoc (pane s p.fringe)]

theorem pane_hits (s : Finset (Fin r.C.d)) (b) :
    Hits (pane s p.fringe * z.L b) (pane s p.fringe) :=
  (Hits.of_idem (pane_idem s p.fringe_idem)).mul_unit (z.L_unit b)

end Glaze

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
