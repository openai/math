module
public import OAI.Yamabe.Manifolds.ThreeTorus
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
The cap is a disk times a two-torus. The slope determines the identification of its collar with a
cylinder over the three-torus.
-/

namespace OAI

/-!
The cap is a product, in coordinates chosen to make the slope dependence
of the boundary parametrization simple. Radius `r`, angle `φ` in turns;
positive collar parameter points **into** the cap.
-/

@[expose] public section
noncomputable section
namespace Yamabe.TorusCap

open Manifolds

/-- The two slopes used in corner surgery. -/
inductive Slope
  | old
  | new
deriving DecidableEq, Inhabited

instance : Fintype Slope := ⟨{.old, .new}, by intro p; cases p <;> simp⟩

def Slope.nat : Slope → ℕ
  | .old => 2
  | .new => 3

/-- The core torus. -/
abbrev CoreTorus := UnitAddCircle × UnitAddCircle

def CoreTorus.loopA (t : ℝ) : CoreTorus := (t, 0)
def CoreTorus.loopB (t : ℝ) : CoreTorus := (0, t)

/-- Closed unit disk. -/
abbrev Disk := {z : ℂ // ‖z‖ ≤ 1}

instance : CompactSpace Disk :=
  isCompact_iff_compactSpace.mp (by
    change IsCompact {z : ℂ | ‖z‖ ≤ 1}
    simpa [Metric.closedBall] using isCompact_closedBall (0 : ℂ) 1)

/-- Torus cap. Its orientation is negative disk × torus. -/
abbrev DiskBundle := Disk × CoreTorus

namespace DiskBundle

def diskCoordinate (w : DiskBundle) : ℂ := w.1.1
def firstAngle (w : DiskBundle) : UnitAddCircle := w.2.1
def secondAngle (w : DiskBundle) : UnitAddCircle := w.2.2

def core (u : CoreTorus) : DiskBundle := (⟨0, by simp⟩, u)

def val (w : DiskBundle) : ℂ × CoreTorus := (w.diskCoordinate, w.2)

/-- Ambient polar map. -/
def polar (p : ℝ × UnitAddCircle × CoreTorus) : ℂ × CoreTorus :=
  (p.1 * (AddCircle.toCircle p.2.1 : ℂ), p.2.2)

/-- Ambient positive-radius parametrization in the marked torus coordinates.
The first component of the input is radius. -/
def markedPolar (p : Slope) (v : ℝ × Tor3) : ℂ × CoreTorus :=
  polar (v.1, -v.2 1, v.2 0 + p.nat • v.2 1, v.2 2)

/-- Ambient radius. -/
def radius (w : ℂ × CoreTorus) : ℝ := ‖w.1‖

lemma radius_markedPolar (p : Slope) (v : ℝ × Tor3) : radius (markedPolar p v) = |v.1| := by
  simp [radius, markedPolar, polar]

def ann (p : Slope) (v : ℝ × Tor3) : DiskBundle :=
  (⟨(markedPolar p ((v.1 ⊓ 1) ⊔ 0, v.2)).1, by
    rw [← radius, radius_markedPolar, abs_of_nonneg le_sup_right]
    exact sup_le inf_le_right zero_le_one⟩,
   (markedPolar p v).2)

lemma val_ann (p : Slope) (v : ℝ × Tor3) (hv : v.1 ∈ Set.Icc 0 1) :
    val (ann p v) = markedPolar p v := by
  simp only [ann, val, diskCoordinate, inf_of_le_left hv.2, sup_of_le_left hv.1]

end DiskBundle
end Yamabe.TorusCap

end

end

end OAI
