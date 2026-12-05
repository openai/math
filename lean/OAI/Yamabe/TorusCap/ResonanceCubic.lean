module
public import OAI.Yamabe.TorusCap.ComplexAdjoint.CubicData
public import OAI.Yamabe.TorusCap.LowModes.Flag
public import OAI.Yamabe.TorusCap.ResonanceSlot
public import OAI.Yamabe.Monopole.TorusCharacters
public import OAI.Yamabe.Monopole.SpinorGauge
public import OAI.Yamabe.Gauge.AffineAction
import OAI.Yamabe.TorusCap.ResonanceWall

namespace OAI

/-!
# The soft cubic at a rank-one matter wall
-/

public noncomputable section
namespace Yamabe.TorusCap.Chambers.Wall
open Yamabe.Monopole Yamabe.Gauge

variable (u : Wall) (k : Fin (u.n + 1))

/-- The root whose coordinate is discarded. -/
abbrev lower : Axis := LowModes.lowerAxis u.t u.axis

/-- At an extreme slot, discarding the indicated weights kills the cubic.
This holds without constraining the resonant root coordinates. -/
theorem cubic_end (hp : k = 0 ∨ k = Fin.last u.n)
    (z : ComplexAdjoint) (w : Spinor) (hz : z ∈ LowModes.transverseSpace u.t) (hw : w ∈ LowModes.spinorSpace u.t)
    (h : u.slot k w = 0) : lowModeCubic z w = 0 :=
  ResonanceWall.cubic_end u k hp z w hz hw h

/-- At a mixed slot there is only one possible monomial in the cubic.
For the homotopy in the wall test we expose a nonvanishing multiple
defining the divisor, with sign agreeing with that of the cubic if that
is not already zero. -/
theorem cubic_mid (i j : Fin u.n) (hi : i.val + 1 = k.val) (hj : j.val = k.val) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (z : ComplexAdjoint) (w : Spinor), z ∈ LowModes.transverseSpace u.t → w ∈ LowModes.spinorSpace u.t →
      u.slot k w = 0 →
      ∃ r : ℝ, 0 ≤ r ∧ lowModeCubic z w =
        r * (κ * ComplexAdjoint.root u.lower z * w (u.weight i) * w (u.weight j).flip).re :=
  ResonanceWall.cubic_mid u k i j hi hj

/-- The monomial is invariant under the diagonal gauge torus. -/
theorem char_mid (i j : Fin u.n) (h : i.val + 1 = j.val) (g : CentralizerGroup ∅) :
    u.lower.tchar g * (u.weight i).tchar g * (u.weight j).flip.tchar g = 1 :=
  ResonanceWall.char_mid u i j h g

/-- At an extreme slot the matter equation is equivariant for the
connected centralizer, not just for the diagonal torus. -/
theorem exists_slotRep (hp : k = 0 ∨ k = Fin.last u.n) :
    ∃ R : SmoothRepresentation (CentralizerGroup u.t.roots) (Fin u.n → ℂ),
      (∀ g w, R.lin g (u.slot k w) = u.slot k (Spinor.gauge g.val w)) ∧
      ∀ (g : CentralizerGroup ∅) x i,
        R.lin (CentralizerGroup.incl (Finset.empty_subset _) g) x i =
          ↑((u.discard k i).tchar g) * x i :=
  ResonanceWall.exists_slotRep u k hp

end Yamabe.TorusCap.Chambers.Wall

end

end OAI
