module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.WindowLaw.Window
import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.WindowProof
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI.RichClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompassAPI.CompassClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure

/-! # Rote on passive windows: closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open ArithmeticIntersections.Arith

public theorem WindowLaw.proved : WindowLaw := by
  have := RichAPI.proved
  have := CompassAPI.proved
  have := EvalMPAPI.proved
  exact window_law (fun m _ _ h e => ⟨_, EvalMPAPI.eval_len m h e⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
