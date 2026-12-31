module

public import OAI.NumberTheory.Langlands.WavePersistence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure

/-! Wave persistence; closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections

public theorem wave_persistence {B B' : Base} (T : Tower B) [T.Valid]
    {m : Arith.Map B.R B'.R} (hp : B.Preserves B' m) :
    (T.map B' m).wave = T.wave ∧ ∀ q, (T.map B' m).waveLie q = T.waveLie q := by
  let := Arith.EvalMPAPI.proved
  exact ⟨T.wave_map hp, T.waveLie_map hp⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
