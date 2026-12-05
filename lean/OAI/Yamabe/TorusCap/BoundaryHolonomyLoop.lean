module
public import OAI.Yamabe.Manifolds.ThreeTorus
public import OAI.Yamabe.Manifolds.TorusQuotient

namespace OAI

/-!
# Integral-slope torus loops

Geometry-independent path convention used in seam holonomies.
The angular coordinates are turns mod one. Travel in the positive
direction specified by the slope vector. The path map extends to all
real times; holonomy uses its restriction to [0,1].
-/

@[expose] public section
noncomputable section

open Yamabe.Manifolds

namespace Yamabe.TorusCap

/-- Straight integral-slope loop based at o. -/
def yLoop (v : Fin 3 → ℤ) (o : Tor3) (t : ℝ) : Tor3 :=
  o + torusQuotient (t • fun i => (v i : ℝ))

lemma yLoop_apply (v : Fin 3 → ℤ) (o : Tor3) (t : ℝ) (i : Fin 3) :
    yLoop v o t i = o i + ((t * (v i : ℝ) : ℝ) : UnitAddCircle) :=
  rfl

@[simp]
lemma yLoop_zero (v : Fin 3 → ℤ) (o : Tor3) : yLoop v o 0 = o := by
  simp [yLoop]

@[simp]
lemma yLoop_one (v : Fin 3 → ℤ) (o : Tor3) : yLoop v o 1 = o := by
  funext i
  simp [yLoop_apply]

lemma yLoop_single (i : Fin 3) (o : Tor3) (t : ℝ) :
    yLoop (Pi.single i 1) o t = o + Pi.single i (t : UnitAddCircle) := by
  funext j
  by_cases hj : j = i <;> simp [yLoop_apply, hj]

end Yamabe.TorusCap

end

end

end OAI
