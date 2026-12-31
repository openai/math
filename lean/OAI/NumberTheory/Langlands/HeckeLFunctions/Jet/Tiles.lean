module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Pauli
public import OAI.NumberTheory.Langlands.ED.Row
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# The four widths of a mixed probe

The marks are the two lists (positive and negative) plus one probing
vector; same mark set on both axes. Take twice-squares of rows with
one coordinate from each axis; the probe at either orthogonal pin. One finite
mixed difference in the resulting quadrilateral isolates the desired
sum of mixed terms, avoiding coefficient subsequences.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ED

theorem twice_nonneg {d : Type} [Finite d] (x : d → GaussRat) :
    (twice x).Nonneg :=
  (Width.nonneg_sq x).smul (by decide)

/-- Coordinate row. -/
def stampRow {d : Type} [DecidableEq d] (i : d) : d → GaussRat :=
  Pi.single i 1

/-- Stamp of one signed list entry, or probe (`none`). -/
abbrev Stamp (d : ℕ) : Type := Option (Bool × Fin d)

/-- Marks of the two axes jointly. -/
abbrev Spread (d : ℕ) : Type := Stamp d ⊕ Stamp d

/-- Bury the natural scaling in the width to reduce elaboration times. -/
def scale {d : Type} (n : ℕ) (W : Width d) : Width d := (n : ℚ) ^ 2 • W

theorem scale_add {d : Type} (n : ℕ) (W V : Width d) :
    scale n (W + V) = scale n W + scale n V := smul_add _ _ _

theorem scale_twice {d : Type} (n : ℕ) (x : d → GaussRat) :
    scale n (twice x) = twice ((n : ℚ) • x) := by
  unfold scale twice
  rw [Width.sq_smul, smul_comm]

theorem scale_eq {d : Type} (n : ℕ) (W : Width d) :
    scale n W = n ^ 2 • W := by
  unfold scale
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem scale_nonneg {d : Type} (n : ℕ) {W : Width d} (h : W.Nonneg) :
    (scale n W).Nonneg := h.smul (sq_nonneg _)

variable {d : ℕ}

/-- Mixed diagonal row. -/
def direct (i : Stamp d) : Spread d → GaussRat := Sum.elim (stampRow i) (stampRow i)

/-- Mixed row with flipped right sign. -/
def reflected (i : Stamp d) : Spread d → GaussRat := Sum.elim (stampRow i) (-(stampRow i))

/-- Row of a list entry. -/
def slip (s : Bool) (r : Fin d) : Spread d → GaussRat := direct (some (s,r))

/-- Probing row. -/
def pin (c : Dial) (d : ℕ) : Bool → (Spread d → GaussRat)
  | false => Sum.elim (c.a • stampRow none) (-c.b • stampRow none)
  | true => Sum.elim (c.b • stampRow none) (c.a • stampRow none)

/-- One vertex width. -/
def sheet (c : Dial) (d : ℕ) (s t : Bool) : Width (Spread d) :=
  twice (pin c d t) + ∑ r : Fin d, twice (slip s r)

/-- Unary width for the split majorant. -/
def bulk (d : ℕ) : Width (Stamp d) := (4 : ℚ) • (1 : Width (Stamp d))

def major (d : ℕ) : Width (Spread d) := (bulk d).sum (bulk d)

private theorem pair_diag (i : Stamp d) :
    twice (direct i) + twice (reflected i) =
      (4 : ℚ) • ((Width.sq (stampRow i)).sum (Width.sq (stampRow i))) := by
  apply Width.ext
  rintro (i|i) (j|j) <;>
    simp [twice, direct, reflected, Rat.smul_def] <;> ring

private theorem major_eq (d : ℕ) :
    major d = ∑ i : Stamp d, (twice (direct i) + twice (reflected i)) := by
  let F : Width (Stamp d) →ₗ[ℚ] Width (Spread d) :=
    (Width.sumLinear ℚ).comp (LinearMap.id.prod LinearMap.id)
  change F (bulk d) = _
  rw [bulk, ← Width.sum_sq_single_one, map_smul, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (pair_diag i).symm

private theorem nonneg_finsetSum {i d : Type} {s : Finset i} {w : i → Width d}
    (h : ∀ x ∈ s, (w x).Nonneg) : (∑ x ∈ s, w x).Nonneg := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Width.nonneg_zero
  | @insert a s _ ih =>
    rw [Finset.sum_insert (by assumption)]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem sheet_nonneg (c : Dial) (d : ℕ) (s t : Bool) : (sheet c d s t).Nonneg :=
  (twice_nonneg _).add (nonneg_finsetSum fun _ _ => twice_nonneg _)

private def both (i : Stamp d) := twice (direct i) + twice (reflected i)

private theorem both_nonneg (i : Stamp d) : (both i).Nonneg :=
  (twice_nonneg _).add (twice_nonneg _)

private theorem both_pin (c : Dial) (d : ℕ) (t : Bool) :
    twice (pin c d t) + twice (pin c d !t) =
      ((c.a ^ 2 + c.b ^ 2) / 2) • both none := by
  wlog ht : t = false
  · rw [add_comm]
    simpa using this c d (!t) (by cases t <;> simp_all)
  subst t
  rw [both, pair_diag]
  apply Width.ext
  rintro (i|i) (j|j) <;> simp [twice, pin, Rat.smul_def] <;> ring

theorem major_nonneg : (major d).Nonneg := by
  rw [major_eq]
  exact nonneg_finsetSum fun i _ => both_nonneg i

def Dial.margin (c : Dial) : ℚ := max 1 ((c.a ^ 2 + c.b ^ 2) / 2)

theorem Dial.one_le_margin (c : Dial) : 1 ≤ c.margin := le_max_left ..

theorem Dial.margin_lt (c : Dial) : c.margin < 2 :=
  max_lt (by decide) (by linarith [c.small])

private theorem part_nonneg (i : Stamp d) (x y : Spread d → GaussRat) (r u : ℚ)
    (h : twice x + twice y = r • both i) (le : r ≤ u) :
    (u • both i - twice x).Nonneg := by
  convert ((both_nonneg i).smul (sub_nonneg.mpr le)).add (twice_nonneg y) using 1
  rw [sub_smul, ← h]
  abel

theorem diff_sheet_nonneg (c : Dial) (d : ℕ) (s t : Bool) :
    (c.margin • major d - sheet c d s t).Nonneg := by
  have e : major d =
      both none + ((∑ r, both (some (s,r))) + ∑ r, both (some (!s,r))) := by
    rw [major_eq, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
    refine congrArg₂ (· + ·) rfl ?_
    cases s
    · exact add_comm _ _
    · rfl
  rw [e, smul_add, smul_add, sheet, add_sub_add_comm, add_sub_right_comm _ _ (∑ r, twice _)]
  refine (part_nonneg _ _ _ _ _ (both_pin c d t) (le_max_right ..)).add ?_
  apply Width.Nonneg.add
  · rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact nonneg_finsetSum fun _ _ =>
      part_nonneg _ _ _ _ _ (one_smul _ _).symm c.one_le_margin
  · exact (nonneg_finsetSum fun _ _ => both_nonneg _).smul
      (le_trans (by decide) c.one_le_margin)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
