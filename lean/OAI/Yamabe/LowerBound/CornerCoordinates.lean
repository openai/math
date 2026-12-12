module

public import OAI.Yamabe.Surgery.CornerCoordinates

/-!
The angular covering of the rectangular corner chart.
-/

namespace OAI

@[expose] public noncomputable section
namespace Yamabe.LowerBound

open Surgery

/-- Cover coordinates for a pair of cylinders. -/
abbrev CornerCoordinates := (ℝ × ℝ) × (ℝ × ℝ)

/-- Wrap both angles. -/
def cornerProjection (x : CornerCoordinates) : CornerCoord := ((x.1.1, x.1.2), (x.2.1, x.2.2))

end Yamabe.LowerBound

end

end OAI
