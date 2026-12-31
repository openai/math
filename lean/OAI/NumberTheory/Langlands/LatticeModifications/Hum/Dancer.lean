module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Voice
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Slab

/-!
# Dancers

Inputs to the dust corner construction, at a possibly very thin scale.
Vox and Screen are in evaluation orientation (reversed from raw cuts).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open Crystal

variable {I : Type} (ι : Type) [Fintype ι] {g : I → Gear} (U : UFrame I)

/-- Voice and screen in the same units. -/
structure View (X : Wire g) (m : I → ℝ) where
  cat : Ac.{0}
  [abel : Abel cat]
  [measured : EMeasured cat]
  wire : cat
  v : Voice U m X wire
  mask : Crystal.Screen ι wire

attribute [instance] View.abel View.measured

/-- Bare limb, with reachability of masks. -/
structure Dancer (X : Wire g) where
  m : I → ℝ
  frame : View ι U X m
  tune : frame.v.Tunable
  fit_lo : frame.v.stamp ⊤ ≤ frame.mask.lo
  fit_hi : frame.mask.hi ≤ frame.v.stamp ⊥

variable {ι U} {X Y Z : Wire g}

namespace Dancer

/-- A powered dancer with the same amplified masks. -/
structure Foot (x : Dancer ι U X) (D : Wire g) where
  frame : View ι U (pair X D) x.m
  size : frame.mask.B = x.frame.mask.B
  units : frame.mask.u = x.frame.mask.u
  carry_mask (s : Set (ι → ℝ)) (hs : MeasurableSet s) (r : Cut X)
      (hr : x.frame.v.stamp r = x.frame.mask.mask s) :
    frame.v.stamp (carry r D) = frame.mask.mask s


/-- Rolls over output at fee thickness `t`, above depth `s`. -/
structure Rolls (x : Dancer ι U X) (s t : I → ℝ) : Prop where
  late : x.frame.mask.lo ≤ x.frame.v.stamp (fun i => (g i).g.floor (s i) (X i))
  next (a : Cut X) (h : x.frame.v.stamp a = x.frame.mask.hi) :
    x.frame.v.stamp (fun i => (g i).g.back (t i) (a i)) ≤ x.frame.mask.lo

/-- High-cost band available for rail tests. -/
def Marked (x : Dancer ι U X) (H : Cut X) (p : ℝ) : Prop :=
  (x.frame.mask.lo ⊔ x.frame.v.stamp H) ⊓ x.frame.mask.hi ≤
    x.frame.mask.mask (simplex 1 p)

structure Tango (Q : Aperture ι) (f : Pair X Y Z)
    (x : Dancer ι U X) (y : Dancer ι U Y) (z : Dancer ι U Z) : Prop where
  bare : ∃ R,
    x.frame.v.Receives y.frame.v z.frame.v f R ∧
    Screen.Splits x.frame.mask y.frame.mask z.frame.mask R

  powered (e : ℝ) (he : 0 < e) : ∃ T : Tolerance, T.ε ≤ e ∧
    ∀ D E : Wire g, Light D → Light E →
    ∃ (a : x.Foot D) (b : y.Foot E) (c : z.Foot (pair D E)) (R : _),
      a.frame.v.Sends b.frame.v c.frame.v (power f D E) R ∧
      Screen.Splits a.frame.mask b.frame.mask c.frame.mask R ∧
      Screen.Single a.frame.mask b.frame.mask c.frame.mask R Q T

end Dancer

end OAI.NumberTheory.Langlands.LatticeModifications.Hum
