module

public import OAI.NumberTheory.Langlands.Probe.Subst
public import OAI.NumberTheory.Langlands.Probe.SectCube.CoordCube

/-!
# The rational diagonal map modeling symmetric roots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Root
open CategoryTheory SectCube Line

abbrev dims (d : ℕ) : Fin d → ℕ := fun _ => 1

variable {d : ℕ}

abbrev S (d) := Sect ℤ (dims d)

/-- Coordinate on a root. -/
def X (i : Fin d) (j : Fin 2) : S d := coord (dims d) i zero_le_one j

@[simp] theorem deg_X (i : Fin d) (j) : (X i j).deg = axis i 1 := deg_coord ..

/-- Linear form at (projective) parameter `r`. -/
def form (i : Fin d) (r : ℚ) : S d where
  deg := axis i 1
  code := (X i 0).code + r • (X i 1).code
  valid := by
    have h (j) := (X i j).valid
    simp only [deg_X] at h
    exact (h _).add ((h _).smul _)

@[simp] theorem deg_form (i : Fin d) (r) : (form i r).deg = axis i 1 := rfl

/-- Coordinates in dimension d become products of linear forms
along all roots. We use `0,1,...,d` as distinct parameters. -/
def sections (d : ℕ) (j : Fin (d+1)) : S d :=
  ∏ i, form i j.val

def diagonal (d : ℕ) (x : ℤ) : Fin d → ℤ := fun _ => x

@[simp]
theorem deg_sections (j) : (sections d j).deg = diagonal d 1 := by
  ext k
  simp only [sections, Sect.deg_prod, deg_form, Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (fun _ _ h => axis_away h.symm _)]
  exact axis_here _ _

abbrev line (d) : Line ℤ (one d) ⥤ Line ℤ (dims d) :=
  Subst.line (sections d) _ deg_sections 0

private theorem level_eq (x : ℤ) :
    0 + x • diagonal d 1 = diagonal d x := by ext; simp [diagonal]

theorem line_obj (x : Unit → ℤ) :
    (line d).obj (bundle _ x) = bundle _ (diagonal d (x ())) := by
  rw [line, Subst.line_obj, level_eq]

theorem line_cube (x : Unit → ℤ) :
    koszul (one d) x () zero_le_one ⋙ line d = cube (sections d) (diagonal d (x ())) := by
  rw [line, Subst.line_cube, level_eq]

end OAI.NumberTheory.Langlands.Probe.Root
