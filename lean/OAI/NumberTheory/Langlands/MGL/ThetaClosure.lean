module

public import OAI.NumberTheory.Langlands.MGL.ThetaAPI
import OAI.NumberTheory.Langlands.MGL.TW.ThetaProof
import OAI.NumberTheory.Langlands.MGL.TW.Geometry
import OAI.LieTheory.Langlands.HaarClosure

/-! # Closure: HaveTheta -/

public section

namespace OAI.NumberTheory.Langlands.MGL

open LieTheory.Langlands

variable (F : Type) [Field F] [NumberField F]

theorem haveTheta : HaveTheta F := by
  have := TW.geometry F
  have := haveUnipotentDHaar F
  exact TW.main F

end OAI.NumberTheory.Langlands.MGL
