module

public import OAI.NumberTheory.Langlands.Jensen.PrimitiveWorks.Primitive
import OAI.NumberTheory.Langlands.Jensen.FinitePower
import OAI.NumberTheory.Langlands.Jensen.PowerControl
import OAI.NumberTheory.Langlands.Jensen.TameReg

/-!
# Scalar primitive criterion, unconditional
-/

namespace OAI.NumberTheory.Langlands.Jensen

universe u v

public theorem primitiveWorks : PrimitiveWorks.{u,v} where
  on hc hU ht := (Power.estimates hc ht _).on hc hU (fun hx => (ht hx).reg)
  joint hc hf hb hr h := h.joint hc hf hb hr

end OAI.NumberTheory.Langlands.Jensen
