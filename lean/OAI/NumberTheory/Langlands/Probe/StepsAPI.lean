module

public import OAI.NumberTheory.Langlands.Probe.Orchid
public import OAI.NumberTheory.Langlands.Probe.Root

/-!
# Root substitution and rectangle seams; staircases
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory Limits DG

/-- Rectangle rule for a pencil of cells in one integer dimension. -/
def SquareLaw {C : TriCat} (Y : ℤ → C) :=
  ∀ x y z t, x ≤ y → x ≤ z → t+x = y+z →
    C.ext (Y x) (Y y ⊞ Y z) (Y t)

variable {ι : Type}

/-- Vary one coordinate. -/
def reseat {G : Type*} (x : ι → G) (i : ι) (t : G) : ι → G :=
  by classical exact Function.update x i t

@[simp] lemma reseat_here {G : Type*} (x : ι → G) (i t) :
    reseat x i t i = t := by classical exact Function.update_self ..

@[simp] lemma reseat_away {G : Type*} (x : ι → G) (i t) {k} (n : k ≠ i) :
    reseat x i t k = x k := by classical exact Function.update_of_ne n ..

lemma reseat_here_eq {G : Type*} (x : ι → G) (i) : reseat x i (x i) = x := by
  funext k
  obtain rfl | h := eq_or_ne k i <;> simp [*]

/-- Every slice satisfies the rectangle rule. -/
def StepsLaw {C : TriCat} (Y : (ι → ℤ) → C) :=
  ∀ x i, SquareLaw (fun t => Y (reseat x i t))

universe u

class RectangleAPI : Prop where
  law {ι : Type} {T : DGCat.{u}} [Stable T]
      (X : (cat ℤ (fun _ : ι => 1) T).Obj) :
    StepsLaw (C := T.triCat) (cell X)

namespace Root


class SeedAPI : Prop where
  accepts (d : ℕ) : (spec ℤ (one d)).Admits (spec ℤ (dims d)) (line d)

section
variable [SeedAPI] (d : ℕ)

/-- Send the coordinates to products of distinct linear forms. -/
abbrev plant := (SeedAPI.accepts d).map

lemma plant_corner (j : ℤ) :
    (plant d).obj (corner _ (pt j)) = corner _ (diagonal d j) :=
  ((SeedAPI.accepts d).map_corner (bundle _ (pt j))).trans
    (congrArg (spec ℤ (dims d)).corner (line_obj _))

/-- From root probes to unary d-probes. -/
abbrev harvest (T : DGCat) := (plant d).pull T

lemma see_harvest (T : DGCat) (j) :
    (harvest d T).h ⋙ see (pt j) = see (diagonal d j) := by
  rw [harvest,see,eval,← Strict.comp_h,Shape.Hom.vert_pull, plant_corner]

end

variable {d : ℕ}

/-- Staircase starting at j (unordered). -/
structure Stair (j : ℤ) (y : Fin d → ℤ) : Prop where
  inj : Function.Injective y
  bounds (i) : j ≤ y i ∧ y i < j+d

def stair (d : ℕ) (j : ℤ) : Fin d → ℤ :=
  fun i => j + (i.val : ℤ)

lemma stair_ok (d j) : Stair j (stair d j) where
  inj := by intro i k; simp [stair]; omega
  bounds i := by unfold stair; omega

end Root
end OAI.NumberTheory.Langlands.Probe
