module

public import OAI.Yamabe.Surgery.ToricCorner.PitchBase

namespace OAI

public section
namespace Yamabe.Surgery.ToricCorner

/-- If torsion is large, the point lies in one of the two ramps. This describes
the shape of a bad-torsion rectangle in the x ramp; the y ramp applies after
swapping coordinates.

`x`, `y` names are not angular; x is pin momentum, y transverse cuff momentum. -/
structure Rectangle (S R D : ℝ) (r : PitchClass) (x y w : ℝ) : Prop where
  xpos : 0 ≤ x
  width_pos : 0 < w
  xpos_le : x ≤ w
  width_small : w ≤ thin R 0.9
  trans_lower : thin R S ≤ y
  trans_upper : y ≤ thin R 0.9
  bright_or_dark :
    (thin R (D - 0.000005) ≤ w*y ∧ 1.99 < D) ∨
    (w*y ≤ thin R (D + 0.000005) ∧ D < 2*S)
  deep : r = .deep → 2*w ≤ thin R (0.55*S)
  special : r = .special → 2*y ≤ thin R (0.55*S)

end Yamabe.Surgery.ToricCorner

end

end OAI
