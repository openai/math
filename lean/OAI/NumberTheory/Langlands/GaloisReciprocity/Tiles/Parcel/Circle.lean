module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Discrete circle grids

Integer Packing (Paper 8) uses an output coordinate x, sampled
from a finite subgroup of the circle. Utilities here:

* `cell n`: round to n cells
* `tooth n`: lift a displacement from a coarser grid
* the rounding ambiguity bound (`cell_list`)
* prime digit equivariance

Errors with the torus coordinates will also use `cell` for floors,
and `ZMod.toAddCircle` for the embedding.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open ZMod

lemma cell_periodic (n : ℕ) :
    Function.Periodic (fun x : ℝ => (⌊(n:ℝ) * x⌋ : ZMod n)) 1 := by
  intro x
  simp [mul_add, Int.floor_add_natCast]

/-- Round down into the cyclic group. -/
def cell (n : ℕ) : UnitAddCircle → ZMod n :=
  (cell_periodic n).lift

lemma cell_coe (n : ℕ) (x : ℝ) :
    cell n x = (⌊(n:ℝ) * x⌋ : ZMod n) := rfl

@[simp] lemma cell_zero (n : ℕ) : cell n 0 = 0 := by
  rw [←AddCircle.coe_zero, cell_coe]
  simp

variable {ℓ m n : ℕ} [NeZero ℓ] [NeZero m] [NeZero n]

lemma cell_add (x : UnitAddCircle) (i : ZMod n) :
    cell n (x + toAddCircle i) = cell n x + i := by
  obtain ⟨i, rfl⟩ := intCast_surjective i
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    rw [toAddCircle_intCast]
    change cell n (((x + (i:ℝ) / n : ℝ)) : UnitAddCircle) = cell n (x : ℝ) + _
    rw [cell_coe, cell_coe, mul_add, mul_div_cancel₀ _ (NeZero.ne (n:ℝ)), Int.floor_add_intCast]
    simp

lemma cell_exact (i : ZMod n) : cell n (toAddCircle i) = i := by
  simpa using cell_add 0 i

lemma dist_view (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) ≤ |x-y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

lemma dist_cell (x : UnitAddCircle) :
    dist x (toAddCircle (cell n x)) ≤ 1 / n := by
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    change dist (x : UnitAddCircle) (toAddCircle (cell n (x : ℝ))) ≤ _
    rw [cell_coe, toAddCircle_intCast]
    refine (dist_view _ _).trans ?_
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    rw [sub_div' hn.ne', abs_div, abs_of_pos hn]
    gcongr
    rw [mul_comm]
    exact abs_le.mpr ⟨by linarith [Int.floor_le ((n:ℝ) * x)], by linarith [Int.lt_floor_add_one ((n:ℝ)*x)]⟩

/-- A small displacement on the grid is a bounded number of cells. -/
lemma small_code (i : ZMod n) (c : ℤ)
    (h : ‖toAddCircle i‖ ≤ (c:ℝ)/n) : ∃ a : ℤ, |a| ≤ c ∧ i = (a : ZMod n) := by
  obtain ⟨i, rfl⟩ := intCast_surjective i
  rw [toAddCircle_intCast, UnitAddCircle.norm_eq] at h
  refine ⟨i - round ((i:ℝ)/n) * n, ?_, by simp⟩
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [le_div_iff₀ hn, ← abs_of_pos hn, ← abs_mul] at h
  rw [abs_of_pos hn, sub_mul, div_mul_cancel₀ _ hn.ne'] at h
  exact_mod_cast h

/-- When m is at least half n, the coarser/finer grid code predicts the n-cell
up to a constant-size list. -/
lemma cell_list (h : n ≤ 2 * m) (x : UnitAddCircle) :
    ∃ a : ℤ, |a| ≤ 4 ∧ cell n x - cell n (toAddCircle (cell m x)) = (a : ZMod n) := by
  apply small_code
  let y := toAddCircle (cell m x)
  change ‖toAddCircle (_ - cell n y)‖ ≤ _
  rw [map_sub, ← dist_eq_norm]
  calc
    _ ≤ (1 : ℝ) / n + 1 / m + 1 / n := (dist_triangle4 _ x y _).trans (by
      gcongr
      · rw [dist_comm]; exact dist_cell x
      · exact dist_cell x
      · exact dist_cell y)
    _ ≤ _ := by
      have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
      have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
      push_cast
      field_simp
      linarith [show (n:ℝ) ≤ 2 * m by exact_mod_cast h]

/-- Lift a shift of the m-grid to an n-grid shift. Use when m ∣ n. -/
def tooth (n : ℕ) (i : ZMod m) : ZMod n := cell n (toAddCircle i)

lemma tooth_int (h : m ∣ n) (i : ℤ) :
    tooth n (i : ZMod m) = (i : ZMod n) * (↑(n/m : ℕ) : ZMod n) ∧
    toAddCircle (tooth n (i : ZMod m)) = toAddCircle (i : ZMod m) := by
  have hm : (m:ℝ) ≠ 0 := NeZero.ne _
  have hn : (n:ℝ) ≠ 0 := NeZero.ne _
  have hr : toAddCircle ((i : ZMod n) * (↑(n/m : ℕ) : ZMod n)) = toAddCircle (i : ZMod m) := by
    rw [show (i : ZMod n) * (↑(n/m : ℕ) : ZMod n) = ((i * ↑(n/m : ℕ) : ℤ) : ZMod n) by rw [Int.cast_mul, Int.cast_natCast],
        toAddCircle_intCast, toAddCircle_intCast]
    congr 1
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div h hm]
    field_simp
  rw [tooth, ←hr, cell_exact]
  simp

lemma tooth_angle (h : m ∣ n) (i : ZMod m) :
    toAddCircle (tooth n i) = toAddCircle i := by
  obtain ⟨i, rfl⟩ := intCast_surjective i
  exact (tooth_int h i).2

lemma tooth_zero (n : ℕ) : tooth n (0 : ZMod m) = 0 := by simp [tooth]

lemma tooth_add (h : m ∣ n) (i j : ZMod m) :
    tooth n (i+j) = tooth n i + tooth n j := by
  apply toAddCircle_injective
  rw [tooth_angle h, map_add, map_add, tooth_angle h, tooth_angle h]

lemma tooth_neg (h : m ∣ n) (i : ZMod m) :
    tooth n (-i) = -(tooth n i) := by
  apply toAddCircle_injective
  rw [tooth_angle h, map_neg, map_neg, tooth_angle h]

lemma tooth_sub (h : m ∣ n) (i j : ZMod m) :
    tooth n (i-j) = tooth n i - tooth n j := by
  rw [sub_eq_add_neg, tooth_add h, tooth_neg h, sub_eq_add_neg]

lemma cell_move (h : ℓ ∣ m) (hn : ℓ ∣ n) (x : ZMod n) (i : ZMod ℓ) :
    cell m (toAddCircle (x + tooth n i)) = cell m (toAddCircle x) + tooth m i := by
  rw [map_add, tooth_angle hn, ←cell_add, tooth_angle h]

lemma cell_move_self (h : m ∣ n) (x : ZMod n) (i : ZMod m) :
    cell m (toAddCircle (x + tooth n i)) = cell m (toAddCircle x) + i := by
  rw [map_add, tooth_angle h, cell_add]

/-! ### Decode a prime digit -/

/-- Read one digit of base ℓ from grid code. For ℓ exactly dividing m.
(Defined with no assumptions using ZMod.cast.) -/
def radix (ℓ : ℕ) (z : ZMod m) : ZMod ℓ :=
  (z.cast : ZMod ℓ) * (↑(m/ℓ : ℕ) : ZMod ℓ)⁻¹

omit [NeZero m] [NeZero ℓ] in
lemma radix_add (h : ℓ ∣ m) (z w : ZMod m) :
    radix ℓ (z+w) = radix ℓ z + radix ℓ w := by
  unfold radix
  rw [cast_add h, add_mul]

lemma radix_tooth (h : ℓ ∣ m) (hc : (m/ℓ).Coprime ℓ) (i : ZMod ℓ) :
    radix ℓ (tooth m i) = i := by
  obtain ⟨i, rfl⟩ := intCast_surjective i
  rw [(tooth_int h i).1, radix, cast_mul h, cast_intCast h, cast_natCast h,
    mul_assoc, (show (↑(m/ℓ) : ZMod ℓ) * (↑(m/ℓ) : ZMod ℓ)⁻¹ = 1 by
      simpa only [natCast_zmod_val] using mul_val_inv hc), mul_one]

omit [NeZero ℓ] in
lemma radix_other (h : ℓ ∣ m) (g : n ∣ m) (hc : ℓ.Coprime n) (i : ZMod n) :
    radix ℓ (tooth m i) = 0 := by
  obtain ⟨i, rfl⟩ := intCast_surjective i
  have : ℓ ∣ m/n := hc.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' g])
  rw [(tooth_int g i).1, radix, cast_mul h, cast_natCast h,
    (natCast_eq_zero_iff _ _).mpr this, mul_zero, zero_mul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
