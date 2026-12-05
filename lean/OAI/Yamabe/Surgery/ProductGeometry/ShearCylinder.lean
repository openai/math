module

public import Mathlib.Topology.Instances.AddCircle.Real

namespace OAI

/-!
# Collar domain conventions

We allow both signs of the momentum. Angle measured in turns.
-/

namespace Yamabe.Surgery.ProductGeometry

/-- Cuff collar cylinder (momentum, angle). -/
public abbrev Cyl := ℝ × AddCircle (1 : ℝ)

/-- Normal cylinder times a transverse type, for seam collars. -/
public abbrev Collar (X : Type*) := Cyl × X

end Yamabe.Surgery.ProductGeometry

end OAI
