module

public import OAI.Yamabe.TorusCap.Slope
public import OAI.Yamabe.Manifolds.ThreeTorus
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
The cap is the product of a closed unit disk and a two-torus. Its collar parameter
increases toward the interior, and angles are measured in turns.
-/

namespace OAI

@[expose] public section
noncomputable section
namespace Yamabe.TorusCap

open Manifolds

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

/-- TorusCap. Its orientation is negative disk × torus. -/
abbrev DiskBundle := Disk × CoreTorus

namespace DiskBundle

-- Ambient coordinates.
def diskCoordinate (w : DiskBundle) : ℂ := w.1.1
def firstAngle (w : DiskBundle) : UnitAddCircle := w.2.1
def secondAngle (w : DiskBundle) : UnitAddCircle := w.2.2

/-- Inclusion of the core. -/
def core (u : CoreTorus) : DiskBundle := (⟨0, by simp⟩, u)

/-- Inclusion of DiskBundle into its ambient. -/
def val (w : DiskBundle) : ℂ × CoreTorus := (w.diskCoordinate, w.2)

/-- Ambient polar map. -/
def polar (p : ℝ × UnitAddCircle × CoreTorus) : ℂ × CoreTorus :=
  (p.1 * (AddCircle.toCircle p.2.1 : ℂ), p.2.2)

/-- Ambient positive-radius parametrization in the marked torus coordinates.
Coordinates (r,x,y,z) give (r,φ,a,b) with φ=−y, a=x+P y, b=z+j y
where P = p.multiplicity and j = p.index. Thus meridian vector (P,−1,j). -/
def markedPolar (p : Slope) (v : ℝ × Tor3) : ℂ × CoreTorus :=
  polar (v.1, -v.2 1, v.2 0 + p.multiplicity • v.2 1, v.2 2 + p.index • v.2 1)

/-- Ambient radius. -/
def radius (w : ℂ × CoreTorus) : ℝ := ‖w.1‖

lemma radius_markedPolar (p : Slope) (v : ℝ × Tor3) : radius (markedPolar p v) = |v.1| := by
  simp [radius, markedPolar, polar]

/-- `cyl`, with radius clipped to [0,1]. -/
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
