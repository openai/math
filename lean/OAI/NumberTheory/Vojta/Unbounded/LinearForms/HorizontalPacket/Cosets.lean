module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Coordinates
public import OAI.NumberTheory.ABC.Decoder.OrbitNormal

/-!
# Cosets and normal forms

With block jumps instead of singleton steps.

Suppose the unitriangular entries are length-`s` Witt vectors over a ring `R`. Distinguish:

* `IsL` — exposed part; jump-`n` entries have slots `< n`.
* `IsH` — hidden part; jump-`n` entries have slots `≥ n`.

The normal form description has two key aspects:

* `g = l*h` factors uniquely in that order; the first factor `N B g`
  is exposed; the second factor is hidden.
* Over `R` of characteristic `p`, multiplying on the right by any hidden
  matrix preserves `N` (`N_mul_right`).

This file proves both, plus functoriality. We also give coordinates
(`Slot`, `cell`) on the exposed locus. Weight estimates follow in another file.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm

open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot smallWt carnot
open OAI.NumberTheory.ABC.Decoder.NormalForm (lo hi slot_lo slot_hi lo_add_hi lo_hi_add)

variable {p d s : ℕ} [Fact p.Prime]
  {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]

variable {B : Shape d s} {l h : G d (W p s R)}

@[expose] section

/-- Exposed: upper entries supported in slots below their jump. -/
def IsL (B : Shape d s) (l : G d (W p s R)) : Prop :=
  ∀ (r : Root d) (j : Fin s), B.jump r ≤ j.val → (entry l r).slot j = 0

/-- Hidden: upper entries supported in slots starting at their jump. -/
def IsH (B : Shape d s) (h : G d (W p s R)) : Prop :=
  ∀ r : Root d, W.Starts (B.jump r) (entry h r)

theorem IsH.one : IsH B (1 : G d (W p s R)) := by
  intro r
  rw [entry_one]
  exact W.Starts.zero

theorem IsL.map (hl : IsL B l) (f : F) : IsL B (Unitriangular.map (W.map f) l) := by
  intro r j hj
  rw [entry_map, W.slot_map, hl r j hj, map_zero]

theorem IsH.map (hh : IsH B h) (f : F) : IsH B (Unitriangular.map (W.map f) h) := by
  intro r j hj
  rw [entry_map, W.slot_map, hh r j hj, map_zero]

theorem IsL.central_mul [NeZero d] (hl : IsL B l) (y : W p s R) :
    IsL B (central d y * l) := by
  intro r j hj
  have h : Root.top d ≠ r := by
    rintro rfl
    rw [B.jump_top] at hj
    exact j.isLt.not_ge hj
  rw [entry_central_mul, ite_eq_right h, zero_add, hl r j hj]

theorem IsH.mul [CharP R p] {h₁ h₂ : G d (W p s R)}
    (hh₁ : IsH B h₁) (hh₂ : IsH B h₂) : IsH B (h₁ * h₂) := by
  intro r
  rw [entry_mul]
  refine ((hh₁ r).add (hh₂ r)).add (W.Starts.sum fun k _ => ?_)
  rw [← B.jump_add r k]
  exact (hh₁ _).mul (hh₂ _)

end

/-! ## Factorization -/

/-- The vector to be split at root `r`, computed recursively in the step.
The sum corrects for multiplication contributions along paths `i<k<j`. -/
def splice (B : Shape d s) (g : G d (W p s R)) (r : Root d) : W p s R :=
  entry g r - ∑ k, lo (B.jump (r.left k)) (splice B g (r.left k)) *
    hi (B.jump (r.right k)) (splice B g (r.right k))
termination_by r.step
decreasing_by
  · exact r.step_left_lt k
  · exact r.step_right_lt k

theorem splice_eq (g : G d (W p s R)) (r : Root d) :
    splice B g r = entry g r - ∑ k, lo (B.jump (r.left k)) (splice B g (r.left k)) *
      hi (B.jump (r.right k)) (splice B g (r.right k)) := by
  rw [splice]

/-- Normal form: the first factor. -/
def N (B : Shape d s) (g : G d (W p s R)) : G d (W p s R) :=
  G.ofEntry fun r => lo (B.jump r) (splice B g r)

/-- Second factor. -/
def tail (B : Shape d s) (g : G d (W p s R)) : G d (W p s R) :=
  G.ofEntry fun r => hi (B.jump r) (splice B g r)

theorem entry_N (g : G d (W p s R)) (r : Root d) :
    entry (N B g) r = lo (B.jump r) (splice B g r) :=
  entry_ofEntry _ _

theorem entry_tail (g : G d (W p s R)) (r : Root d) :
    entry (tail B g) r = hi (B.jump r) (splice B g r) :=
  entry_ofEntry _ _

theorem isL_N (B : Shape d s) (g : G d (W p s R)) : IsL B (N B g) := by
  intro r j hj
  rw [entry_N, slot_lo, ite_eq_right hj.not_gt]

theorem isH_tail (B : Shape d s) (g : G d (W p s R)) : IsH B (tail B g) := by
  intro r j hj
  rw [entry_tail, slot_hi, ite_eq_left hj]

theorem factor (B : Shape d s) (g : G d (W p s R)) : N B g * tail B g = g := by
  apply entry_ext
  intro r
  rw [entry_mul]
  simp only [entry_N, entry_tail]
  rw [lo_add_hi, splice_eq, sub_add_cancel]

/-- Running the algorithm on a product recovers the factors. -/
theorem splice_mul (hl : IsL B l) (hh : IsH B h) (r : Root d) :
    splice B (l * h) r = entry l r + entry h r := by
  induction r using (measure Root.step).wf.induction with
  | h r ih =>
    rw [splice_eq, entry_mul, add_sub_assoc, add_eq_left, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih _ (r.step_left_lt k), ih _ (r.step_right_lt k),
      (lo_hi_add (hl _) (hh _)).1, (lo_hi_add (hl _) (hh _)).2]

theorem N_unique (hl : IsL B l) (hh : IsH B h) : N B (l * h) = l := by
  apply entry_ext
  intro r
  rw [entry_N, splice_mul hl hh, (lo_hi_add (hl _) (hh _)).1]

theorem tail_unique (hl : IsL B l) (hh : IsH B h) : tail B (l * h) = h := by
  have hf := factor B (l * h)
  rw [N_unique hl hh] at hf
  exact mul_left_cancel hf

theorem map_N (f : F) (g : G d (W p s R)) :
    Unitriangular.map (W.map f) (N B g) = N B (Unitriangular.map (W.map f) g) := by
  have hf := N_unique ((isL_N B g).map f) ((isH_tail B g).map f)
  rw [← map_mul, factor] at hf
  exact hf.symm

theorem IsL.N_eq_self (hl : IsL B l) : N B l = l := by
  simpa only [mul_one] using N_unique hl .one

section
variable [CharP R p]

theorem N_mul_right (g : G d (W p s R)) (hh : IsH B h) : N B (g * h) = N B g := by
  have hf := N_unique (isL_N B g) ((isH_tail B g).mul hh)
  rw [← mul_assoc, factor] at hf
  exact hf

@[simp] theorem N_mul_N (g g' : G d (W p s R)) : N B (g * N B g') = N B (g * g') := by
  rw [← N_mul_right _ (isH_tail B g'), mul_assoc, factor]

end

/-! ## Coordinates -/

/-- Read all exposed slots (directly on a matrix, without normalizing). -/
@[expose] def coords (B : Shape d s) (g : G d (W p s R)) (v : Slot B) : R :=
  (entry g v.root).slot v.idx

/-- Form an exposed matrix. -/
def cell (p : ℕ) [Fact p.Prime] (x : Slot B → R) : G d (W p s R) :=
  G.ofEntry fun r =>
    W.mk fun j => if h : j.val < B.jump r then x ⟨r, j, h⟩ else 0

theorem slot_cell (x : Slot B → R) (r : Root d) (j : Fin s) :
    (entry (cell p x) r).slot j = if h : j.val < B.jump r then x ⟨r, j, h⟩ else 0 := by
  rw [cell, entry_ofEntry]

theorem isL_cell (x : Slot B → R) : IsL B (cell p x) := by
  intro r j hj
  rw [slot_cell, dite_eq_right hj.not_gt]

@[simp] theorem coords_cell (x : Slot B → R) : coords B (cell p x) = x := by
  funext v
  rw [coords, slot_cell, dite_eq_left v.lt]

theorem IsL.cell_coords (hl : IsL B l) : cell p (coords B l) = l := by
  apply entry_ext
  intro r
  ext j
  rw [slot_cell]
  split
  · rfl
  · next h => exact (hl _ _ (not_lt.mp h)).symm

@[simp] theorem N_cell (x : Slot B → R) : N B (cell p x) = cell p x :=
  (isL_cell x).N_eq_self

@[simp] theorem cell_coords_N (g : G d (W p s R)) :
    cell p (coords B (N B g)) = N B g :=
  (isL_N B _).cell_coords

theorem map_coords (f : F) (g : G d (W p s R)) (v : Slot B) :
    f (coords B g v) = coords B (Unitriangular.map (W.map f) g) v := rfl

theorem map_cell (f : F) (x : Slot B → R) :
    Unitriangular.map (W.map f) (cell p x) = cell p (fun v => f (x v)) := by
  apply entry_ext
  intro r
  ext j
  rw [entry_map, W.slot_map, slot_cell, slot_cell]
  split
  · rfl
  · rw [map_zero]

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
