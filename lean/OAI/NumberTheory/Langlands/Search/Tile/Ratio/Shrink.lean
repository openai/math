module

public import OAI.NumberTheory.Langlands.Search.Tile.Staff

/-!
# Portability through zoom

An integer ratio ≥ B dividing the mesh chunk allows us to exactly
recover menu shapes at a larger zoom, with stamps compatible with
every bin and within the early height.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

variable {g n : ℕ} {a : Ax g} {r : ℕ}

structure Ratio (g n r : ℕ) : Prop where
  le : B n ≤ r
  dvd : r ∣ chunk g n

namespace Ratio
variable (h : Ratio g n r)
include h

lemma pos : 0 < r := (B_pos n).trans_le h.le

lemma mesh_dvd : r ∣ M g n := by
  rw [← chunk_mul]
  exact dvd_mul_of_dvd_left h.dvd _

lemma mesh_le : M g n / r ≤ chunk g n :=
  Nat.div_le_div_left h.le (B_pos n)

/-- Recenter a column at the larger zoom. -/
def col (_h : Ratio g n r) (i : ℕ) := i / r + (M g n - M g n / r)

lemma col_lt {i j : ℕ} (hd : r ∣ j) (lt : i < j) :
    h.col i < h.col j :=
  Nat.add_lt_add_right ((Nat.div_lt_iff_lt_mul h.pos).mpr
    (lt.trans_eq (Nat.div_mul_cancel hd).symm)) _

lemma col_le (i) (hi : i ≤ 2 * M g n) : h.col i ≤ M g n + chunk g n := by
  unfold col
  have e : i/r ≤ _ := Nat.div_le_div_right hi
  rw [Nat.mul_div_assoc 2 h.mesh_dvd] at e
  have := h.mesh_le
  have := chunk_le g n
  omega

lemma left_le (b : Bin n) (i) : coreLeft (0 : Ax g) b ≤ h.col i := by
  have : (b.val + 2 + 1) * chunk g n ≤ M g n := by
    rw [← chunk_mul, mul_comm (chunk g n)]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [add_mul, one_mul] at this
  rw [coreLeft, ite_eq_left (by rfl), col]
  have := h.mesh_le
  refine le_trans ?_ (Nat.le_add_left _ _)
  omega

lemma right_le (b : Bin n) (i) (hi : i ≤ 2 * M g n) :
    h.col i ≤ coreRight (0 : Ax g) b := by
  rw [coreRight, ite_eq_left (by rfl)]
  rw [add_comm]
  exact (h.col_le i hi).trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _)

lemma x_col {z z' : Zoom g n 0} (e : z'.band = z.band * r)
    {i} (hd : r ∣ i) : z'.x (h.col i) = z.x i := by
  have := h.pos
  have := M_pos g n
  have pr : (r : ℝ) ≠ 0 := by positivity
  simp only [Zoom.x, Zoom.origin, ite_eq_left (show (0 : Ax g).val = 0 by rfl), Zoom.dx, colspan_zero, e, col,
    Nat.cast_add, Nat.cast_sub (Nat.div_le_self ..), Nat.cast_div hd pr,
    Nat.cast_div h.mesh_dvd pr]
  field_simp
  ring

lemma y {z z' : Zoom g n a} (e : z'.depth = z.depth * r)
    {i} (hd : r ∣ i) : z'.y (i/r) = z.y i := by
  have := h.pos
  rw [Zoom.y,Zoom.y,Zoom.dy,Zoom.dy,e,Nat.cast_div hd (by positivity)]
  field_simp

lemma shrink (z z' : Zoom g n a)
    (hb : z'.band = if a = 0 then z.band * r else z.band)
    (hd : z'.depth = z.depth * r)
    (d : Menu n) :
    (z.shape (d.stamp a)).Local z' := by
  let s := d.stamp a
  have ok : s.OK := d.ok _
  have early : s.height/r ≤ chunk g n := (Nat.div_le_div_right ok.top).trans h.mesh_le
  have top := early.trans (chunk_le ..)
  have y : z'.y (s.height/r) = z.y s.height :=
    h.y hd (dvd_mul_of_dvd_left h.dvd _)
  cases a using Fin.cases with
  | zero =>
    rw [ite_eq_left rfl] at hb
    have dl : r ∣ s.left := dvd_mul_of_dvd_right h.dvd _
    have dr : r ∣ s.right := dvd_add (dvd_mul_of_dvd_right h.dvd _) h.mesh_dvd
    refine ⟨⟨h.col s.left, h.col s.right, s.height/r⟩,
      ⟨⟨h.col_lt dr ok.lt, ?_, top⟩, early, fun b => h.left_le b _,
       fun b => h.right_le b _ ok.right⟩,
      Shape.ext (h.x_col hb dl) (h.x_col hb dr) y⟩
    exact (h.right_le d.1 _ ok.right).trans (core_ok _ _).2
  | succ i =>
    rw [ite_eq_right i.succ_ne_zero] at hb
    have x j : z'.x j = z.x j := by simp only [Zoom.x,Zoom.dx,Zoom.origin,hb]
    exact ⟨⟨s.left,s.right,s.height/r⟩,
      ⟨⟨ok.lt, ok.right, top⟩, early, fun _ => le_rfl, fun _ => le_rfl⟩,
      Shape.ext (x _) (x _) y⟩

end Ratio
end OAI.NumberTheory.Langlands.Search.Tile
