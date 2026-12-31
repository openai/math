module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Gate certificates for slot geometry

The raw pressure mechanism ("tight coverage" on the evaluation side)
can use these predicates one microscopic context at a time. Cones are
open cones of **relative** depth, even when there is an initial depth.

A grid chooses subsets of prescribed sizes from infinite alphabets.
Interpolating to the near depth is done *label by label*, before summing
over the grid; `Opens` applies after this interpolation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal

variable {ι : Type*}

structure GoodCone (K : Set (ι → ℝ)) : Prop where
  isOpen : IsOpen K
  convex : Convex ℝ K
  pos {z} : z ∈ K → ∀ i, 0 < z i
  smul_mem {a : ℝ} {z} : 0 < a → z ∈ K → a • z ∈ K

/-- For a test at a fixed context: if it fits the requests at two boxes, then
it fits at any chord box with interpolated fee. -/
structure Gate (K : Set (ι → ℝ)) (D : (ι → ℝ) → ℝ → Prop) : Prop where
  radial {z h t} : z ∈ K → 0 < t → t ≤ (1 : ℝ) → D z h → D (t • z) (t * h)
  chord {z z' h h' a b} : z ∈ K → z' ∈ K → D z h → D z' h' →
    0 ≤ a → 0 ≤ b → a + b = (1 : ℝ) → D (a • z + b • z') (a * h + b * h')

open Classical in
def rise (z : ι → ℝ) (η : ℝ) (i : ι) := z + Pi.single i η

def dip (z : ι → ℝ) (η : ℝ) := z - fun _ => η

structure CanRise (K : Set (ι → ℝ)) (z : ι → ℝ) (η : ℝ) : Prop where
  pos : 0 < η
  center : z ∈ K
  upper (i : ι) : rise z η i ∈ K
  lower : dip z η ∈ K
  turn : (z + fun _ => η) ∈ K

/-- Interpolate *one* terminal of the grid to smaller depth.
`D(B)` for the box at the center. -/
def Reaches (D : ℝ → Prop) (terminal : ℝ → ℝ → Prop) :=
  ∀ (R r B b b' : ℝ), 0 < r → r < R → 0 ≤ B → B ≤ b →
    b' < B + r / R * (b - B) → D B → terminal R b → terminal r b'

variable [Fintype ι]

/-- Final step from uniform terminal coverage and neighbors to a positive
increment at the center. The ratio of grid size to speed tends to `a` in
each coordinate. `terminal r h` uses terminal depth parameter `r > 0`,
height `h`, uniformly on that rectangular grid.

Used where `CanRise` and `0 < a`. -/
def Opens (z : ι → ℝ) (η a : ℝ) (D : (ι → ℝ) → ℝ → Prop)
    (terminal : ℝ → ℝ → Prop) :=
  ∀ (γ : ι → ℝ) (u B δ r h : ℝ), 0 ≤ γ → 0 < u → 0 ≤ B → 0 < δ → 0 < r →
    B + δ * η + (u + (Fintype.card ι + (1 : ℝ)) * δ) * (η + r / a) < h →
    D z B →
    (∀ i, D (rise z η i) (B + η * γ i)) →
    D (dip z η) (B - η * ((∑ i, γ i) + u)) →
    terminal r h → D z (B + δ * η)

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal

