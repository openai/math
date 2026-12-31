module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SurfaceAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Inequality
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Merge
import OAI.NumberTheory.Langlands.FundamentalCurve.Random.API.Closure

/-!
# Proof of the surface theorem
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

theorem SurfaceTheory.proved : SurfaceTheory := by
  have := Random.API.proved
  exact {
    surface := fun h r => r.law h
    quad := fun h => h.quad
    compat := fun h => h.compat
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
