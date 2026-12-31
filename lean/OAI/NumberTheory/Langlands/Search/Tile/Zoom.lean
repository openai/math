module

public import OAI.NumberTheory.Langlands.Search.Tile.Stamp
public import OAI.NumberTheory.Langlands.Search.Geo

/-!
# Mesh rectangles at physical scales

In each axis there's a zoom, in the principal axis setting column width as well
as age step. This translates our stamp into a physical rectangle.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile

/-- Physical rectangle, independent of zoom. -/
@[ext] structure Shape where
  left : ℝ
  right : ℝ
  height : ℝ

def Shape.width (r : Shape) : ℝ := r.right - r.left
def Shape.area (r : Shape) : ℝ := r.width * r.height

/-- Capacity charge, for a shape replicated over strata at a given axis. -/
def Shape.charge {g : ℕ} (r : Shape) (n : ℕ) (a : Ax g) : ℝ :=
  if a.val = 0 then Geo.charge n r.left r.right r.height
  else (N n : ℝ) ^ 3 * r.height

structure Zoom (g n : ℕ) (a : Ax g) where
  band : ℝ
  depth : ℝ

variable {g n : ℕ} {a : Ax g}

namespace Zoom

variable (z : Zoom g n a)

def vol : ℝ := z.band * z.depth
def dx : ℝ := z.band / colspan g n a
def dy : ℝ := z.depth / M g n
def unit : ℝ := z.dx * z.dy
def origin : ℝ := if a.val = 0 then -z.band else 0
def x (j : ℕ) : ℝ := z.origin + z.dx * j
def y (k : ℕ) : ℝ := z.dy * k

def shape (s : Stamp g n a) : Shape :=
  ⟨z.x s.left, z.x s.right, z.y s.height⟩


@[simp] lemma shape_height (s) : (z.shape s).height = z.y s.height := rfl
@[simp] lemma y_zero : z.y 0 = 0 := by simp [y]
@[simp] lemma y_top : z.y (M g n) = z.depth :=
  div_mul_cancel₀ _ (M_pos' ..).ne'
@[simp] lemma x_zero : z.x 0 = z.origin := by simp [x]

lemma x_end : z.x (cols g n a) = z.origin + z.band * spread a := by
  have : (colspan g n a : ℝ) ≠ 0 := (Nat.cast_pos.mpr (colspan_pos ..)).ne'
  rw [x, cols_cast, dx, mul_comm (spread a), ← mul_assoc,
    div_mul_cancel₀ _ this]

lemma width (s : Stamp g n a) :
    (z.shape s).width = z.dx * (s.right - (s.left : ℝ)) := by
  simp only [Shape.width, shape, x]
  ring

lemma area {s : Stamp g n a} (hs : s.OK) :
    (z.shape s).area = z.unit * s.squares.ncard := by
  rw [Shape.area, width, shape_height, y, s.card_squares hs, Nat.cast_mul,
    Nat.cast_sub hs.lt.le, unit]
  ring

lemma stripe_area (j k) :
    (z.shape (Stamp.stripe j k)).area = z.unit * k := by
  rw [Shape.area, width, shape_height, y, unit]
  simp [Stamp.stripe, mul_assoc]

lemma unit_mul :
    z.unit * (colspan g n a : ℝ) * M g n = z.vol := by
  have : (colspan g n a : ℝ) ≠ 0 := (Nat.cast_pos.mpr (colspan_pos ..)).ne'
  rw [unit, dx, dy, mul_right_comm _ (z.depth / _), div_mul_cancel₀ _ this,
    mul_assoc, div_mul_cancel₀ _ (M_pos' ..).ne', vol]


lemma unit_mul_card :
    z.unit * Fintype.card (Square g n a) = z.vol * spread a := by
  simp only [Square, Age, Col, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, cols_cast, ← z.unit_mul]
  ring

structure OK (c : ℝ) : Prop where
  band_pos : 0 < z.band
  depth_pos : 0 < z.depth
  region : a = 0 → z.band ≤ Geo.xMax n ∧ z.depth ≤ Geo.yMax n c
  jet : a ≠ 0 → z.band = 1 ∧ z.depth ≤ 1

namespace OK
variable {z} {c : ℝ} (hz : z.OK c)
include hz

lemma vol_pos : 0 < z.vol := mul_pos hz.band_pos hz.depth_pos

lemma dx_pos : 0 < z.dx := div_pos hz.band_pos (Nat.cast_pos.mpr (colspan_pos ..))
lemma dy_pos : 0 < z.dy := div_pos hz.depth_pos (M_pos' ..)
lemma unit_pos : 0 < z.unit := mul_pos hz.dx_pos hz.dy_pos

lemma x_mono : StrictMono z.x := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) hz.dx_pos) _

lemma y_mono : StrictMono z.y := fun _ _ h =>
  mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) hz.dy_pos

lemma y_nonneg (j) : 0 ≤ z.y j := z.y_zero ▸ hz.y_mono.monotone (Nat.zero_le j)

lemma y_le {j} (h : j ≤ M g n) : z.y j ≤ z.depth :=
  (hz.y_mono.monotone h).trans_eq z.y_top

lemma width_pos {s : Stamp g n a} (hs : s.OK) :
    0 < (z.shape s).width :=
  sub_pos.mpr (hz.x_mono hs.lt)

lemma area_nonneg {s : Stamp g n a} (hs : s.OK) :
    0 ≤ (z.shape s).area :=
  mul_nonneg (hz.width_pos hs).le (hz.y_nonneg _)


omit hz

lemma rect {z : Zoom g n 0} (hz : z.OK c) {s : Stamp g n 0} (hs : s.OK) :
    Geo.RectOK n c (z.x s.left) (z.x s.right) (z.y s.height) := by
  obtain ⟨hx, hy⟩ := hz.region rfl
  refine ⟨?_, (hz.x_mono hs.lt).le, ?_, hz.y_nonneg _, (hz.y_le hs.top).trans hy⟩
  · refine le_trans ?_ (hz.x_mono.monotone (Nat.zero_le _))
    rw [x_zero]
    exact neg_le_neg hx
  · refine (hz.x_mono.monotone hs.right).trans (le_trans ?_ hx)
    rw [x_end, spread_zero]
    change -z.band + _ ≤ _
    exact le_of_eq (by ring)

variable {i : Fin g} {ζ : Zoom g n i.succ} (hζ : ζ.OK c)
include hζ

lemma y_mem {j} (h : j ≤ M g n) : ζ.y j ∈ Set.Icc 0 1 :=
  ⟨hζ.y_nonneg _, (hζ.y_le h).trans (hζ.jet i.succ_ne_zero).2⟩

lemma unit_eq : ζ.unit = ζ.dy := by
  simp [unit, dx, (hζ.jet i.succ_ne_zero).1]

lemma width_one {s : Stamp g n i.succ} (hs : s.OK) :
    (ζ.shape s).width = 1 := by
  simp [width, dx, hs.one_col.1, hs.one_col.2, (hζ.jet i.succ_ne_zero).1]

lemma area_eq {s : Stamp g n i.succ} (hs : s.OK) :
    (ζ.shape s).area = ζ.y s.height := by
  rw [Shape.area, hζ.width_one hs, shape_height, one_mul]

end OK
end Zoom
end OAI.NumberTheory.Langlands.Search.Tile
