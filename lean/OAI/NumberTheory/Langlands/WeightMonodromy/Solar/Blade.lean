module

public import OAI.Analysis.Langlands.Square.Measure
public import OAI.NumberTheory.Langlands.Bose.Liquid
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Seeds: square blade

The basic exact sensors, used early in Wave. Variant of Paper VIII, U-S1:
face-wise square measurement and detectors with extra guards. Here the pulse is at unit ray time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Bose Analysis.Langlands.Square MeasureTheory

/-- A blade on one face of the square, with width `w` and taper parameter `n`. -/
structure Blade where
  face : Face
  a : ℝ
  w : ℝ
  n : ℝ
  a_pos : 0 < a
  w_pos : 0 < w
  w_le : w ≤ 1 / 4
  n_ge : 1 ≤ n

namespace Blade

variable (b : Blade)

def u : ℂ → ℝ := proj b.face

def v : ℂ → ℝ := proj (b.face + 1)

def c : ℝ := b.a * (1 + b.w)

def rim (z : ℂ) : ℝ :=
  min (b.u z) (b.n * min (min (b.u z - b.a) (b.c - b.u z))
    (min (b.u z + b.v z) (b.u z - b.v z)))

def pulse (z : ℂ) : ℝ := max (b.rim z) 0

def margin : ℝ := Real.log (2 / b.w)

/-- Fee for detector when the archimedean log bound for the observable
is `L`. Includes a generous absolute overhead. -/
def fee (L : ℝ) : ℝ :=
  L * (∫ z, b.pulse z ∂slice) + 60000 * b.margin * b.w * area / b.a

theorem n_pos : 0 < b.n := zero_lt_one.trans_le b.n_ge

theorem a_lt : b.a < b.c := lt_mul_of_one_lt_right b.a_pos (lt_add_of_pos_right _ b.w_pos)

theorem pulse_nonneg (z : ℂ) : 0 ≤ b.pulse z := le_max_right ..

theorem pulse_le (z : ℂ) : b.pulse z ≤ D z :=
  max_le ((min_le_left _ _).trans (proj_le_D _ _)) (D_nonneg _)

theorem pulse_pos_iff {z : ℂ} :
    0 < b.pulse z ↔ (b.a < b.u z ∧ b.u z < b.c) ∧ |b.v z| < b.u z := by
  simp only [pulse, rim, lt_max_iff, lt_irrefl, or_false, lt_min_iff,
    mul_pos_iff_of_pos_left b.n_pos, sub_pos, ← neg_lt_iff_pos_add', abs_lt]
  constructor
  · exact And.right
  · exact fun h => ⟨b.a_pos.trans h.1.1, h⟩

theorem radius {z : ℂ} (h : 0 < b.pulse z) :
    D z = b.u z := by
  rcases b.pulse_pos_iff.mp h with ⟨⟨ha, _⟩, hv⟩
  rw [D_eq_max b.face]
  change max |b.u z| |b.v z| = b.u z
  rw [abs_of_pos (b.a_pos.trans ha), max_eq_left hv.le]

end Blade

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
