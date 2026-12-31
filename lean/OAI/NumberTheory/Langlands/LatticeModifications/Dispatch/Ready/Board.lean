module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Savory
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Economy
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Parade.Display

/-!
Deriving paired era detector from the two levels of probes:
rectangular staging and unary catering.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch

open Supply Custodian Worth PIT

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {q : Nat.Primes}
  [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K}

structure Ready (H : Fleet R q) (l : S.Scope q) : Prop where
  detector {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
      {allows : Province l → Prop}
      {y : ℕ → S.QuakeShape} {t : Terrain l y}
      {I : Type} {M : Machine I} {w : Lamps M}
      {h : Holders w} {b : Books h.gears} {P : Parade H t b}
      {r : PIT.Station I} {D : Deck r.U} {z : Booklet h b s.Pair} :
    P.Display r D z → e.Valid → Savory s e.P allows →
    Stage r D e z → Worth.Detector r D e z allows

end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
