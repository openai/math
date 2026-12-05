module

public import OAI.Yamabe.Surgery.Pants.CollarData
public import OAI.Yamabe.Surgery.BlockLabels
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace OAI

/-!
# Rotations and shear for a pants identification

We construct the transverse rotation and shear auxiliary maps for
each seam `e : Seam` (first cuff → second cuff).

The seam identification at zero momentum will send

    (θ,z) ↦ (-σ • (θ + e.alpha z), e.rot (e.iso z)).

Here `e.iso` is a signed isometry, exchanging sides just at seam 1
where the manuscript has a basing correction. `e.rot` rotates the
target cuffs so that very thin collar angles identify by pure sign,
not just modulo ℤ but for specific lifts chosen for the group
calculation. `e.alpha` is affine in cuff angles, with slope
`e.twist i` and constant `e.shift i` (shift only when σ=-1).

We give `e.alpha` by explicit real lifts on the two panels. Their jumps
at the three rear edges are integral. This works by the zero sum of
twists; we blend the prescribed cuff values in Klein coordinates.

`e.rot` is obtained from a derivative so as to remove rotation flux;
`e.rotPhase` will be used to interpolate on the geometry side.
-/

public section
noncomputable section
namespace Yamabe.Surgery.Seam

open Pants Klein

local notation "A" => AddCircle (1 : ℝ)
variable (e : Seam)

@[expose] def flip : Seam → Bool :=
  six false true false false false false

@[expose] def iso : Pants → Pants := Pants.symm e.perm e.flip

@[expose] def isoInv : Pants → Pants := Pants.symm e.perm.symm e.flip

/-! ## Rotation -/

@[expose] def rotLo : ℝ := 1/2000

@[expose] def rotHi : ℝ := 1/1000

/-- Which lift of rear panel to use at target cuff j. At seam 1:
-.5 for 9 and .5 for ℓ,k. Otherwise the front maps to front under iso. -/
@[expose] def rearShift (j : Fin 3) : ℝ :=
  if e.flip then (if j = 0 then -(1/2) else 1/2) else 0

/-- Amount of rotation to perform at target cuff j. -/
@[expose] def rotFinal (j : Fin 3) : ℝ :=
  mark j - (e.sign : ℝ) * mark (e.perm.symm j) - e.rearShift j

/-- Unit rotation potential on a cuff collar. -/
@[expose] def rotK (p : ℝ) : ℝ :=
  p * Real.smoothTransition (7/2 - 4000*p)

/-- Rotation profile on target collar j (lift to real). -/
def rotAdd (j : Fin 3) (p : ℝ) : ℝ := e.rotFinal j * deriv rotK p

theorem rotAdd_def (j : Fin 3) (p : ℝ) :
    e.rotAdd j p = e.rotFinal j * deriv rotK p := by rfl

/-- Supported in [rotLo,rotHi] with derivative p * rotAdd'. -/
@[expose] def rotPhase (j : Fin 3) (p : ℝ) : ℝ :=
  p * e.rotAdd j p - e.rotFinal j * rotK p

open Classical in
@[expose] def rotateBy (f : Fin 3 → ℝ → ℝ) (z : Pants) : Pants :=
  if h : ∃ j, z ∈ band j then
    let j := Classical.choose h
    let v := inverseCollar j z
    Pants.cuff j (v.1, v.2 + (f j v.1 : A))
  else z

/-- Diffeomorphism rotating cuffs on the target pants. -/
def rot : Pants → Pants := rotateBy e.rotAdd

theorem rot_def : e.rot = rotateBy e.rotAdd := by rfl

def rotInv : Pants → Pants := rotateBy (-e.rotAdd)

theorem rotInv_def : e.rotInv = rotateBy (-e.rotAdd) := by rfl

/-! ## Shear -/

local notation "B" => ℝ × ℝ

namespace Alpha

/-- Rear jump at edge j, chosen so
`edgeJump e (i-1) - edgeJump e (i+1) = e.twist i`. -/
@[expose] def edgeJump : Fin 3 → ℤ := triple (-e.twist 2) 0 (e.twist 0)

/-- Window supported on p < 1/4, equal to 1 for p ≤ width. -/
@[expose] def windowFn (p : ℝ) : ℝ := Real.smoothTransition (2 - 8*p)

@[expose] def baseline (b : Bool) (x : B) : ℝ :=
  if b then ∑ j, windowFn (toSeam j x).1 * (edgeJump e j : ℝ)
  else 0

@[expose] def affineCuff (b : Bool) (i : Fin 3) (t : ℝ) : ℝ :=
  e.twist i * cAngle b i t + e.shift i +
    if b then (edgeJump e (i+1) : ℝ) else 0

@[expose] def liftPanel (b : Bool) (x : B) : ℝ :=
  baseline e b x +
    ∑ i, windowFn (toCuff i x).1 * (affineCuff e b i (toCuff i x).2 - baseline e b x)

end Alpha

/-- Real lift on the front panel. Defined on both panels by reflection. -/
def alphaLift (z : Pants) : ℝ := Alpha.liftPanel e false z.coordinate

theorem alphaLift_def (z : Pants) :
    e.alphaLift z = Alpha.liftPanel e false z.coordinate := by rfl

/-- Shear translation on the source pants. -/
def alpha (z : Pants) : A :=
  ↑(Alpha.liftPanel e (Classical.choose z.foldHeight_mem) z.coordinate)

theorem alpha_def (z : Pants) :
    e.alpha z = ↑(Alpha.liftPanel e (Classical.choose z.foldHeight_mem) z.coordinate) := by rfl

end Yamabe.Surgery.Seam

end

end

end OAI
