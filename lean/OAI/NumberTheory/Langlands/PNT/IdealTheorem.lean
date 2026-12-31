module

public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.NumberTheory.Langlands.PNT.Primes
public import OAI.NumberTheory.Langlands.DegreeOne

/-! Prime ideal theorem interface (unconditional; no CFT). -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PNT

class IdealTheorem : Prop extends PrimeTheorem where
  /-- Prime ideal theorem of a fixed number field. -/
  all (F : Type) [Field F] [NumberField F] :
    HasPNT (ideals F) (fun _ => (1 : ℝ)) 1
  /-- Still true for degree one prime ideals only. -/
  degree_one (F : Type) [Field F] [NumberField F] :
    HasPNT (ideals F) (fun v => if v.q = v.p.val then (1 : ℝ) else 0) 1
  neBot (F : Type) [Field F] [NumberField F] :
    (degreeOne F).NeBot

end OAI.NumberTheory.Langlands.PNT
