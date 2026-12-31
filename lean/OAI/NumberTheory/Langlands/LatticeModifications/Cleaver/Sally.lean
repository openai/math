module
public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Sealed.Seal

/-! # At a live yaw, both wings are on sale -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open PIT Supply Wall Peak Lighthouse Clerk

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}
    {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
    {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
    {r : Roster} {B : Wall.Shape r} {v : Arena B M} {x : Pod B M}
    {Q : Ministry.Floor v.wheel h e} {i : Sail e x}
    {c : Caller x L}
variable [Serre.Available.{0}]

theorem unary_sale
    (slots : x.F.slots = {s.slot i.d})
    (reins : Q.Reins (v := v) i.π i.d c)
    (sealing : Q.Sealed)
    (sound : e.P.O.Sound)
    (pos : 0 ≤ Q.W)
    {a} (valid : e.P.O.Valid (i.fee a))
    (w : Qty) (b : Batch M.N) (k : Bool) :
    Fissure.Sale v.wheel w x.F.slots
      ((chest Q i.d (i.fee a) w b).vault k)
      (c.fee.cut a k) := by
  rw [slots]
  cases k with
  | false =>
    rw [reins.high]
    exact sealing.sale _ _ valid
  | true =>
    rw [reins.low]
    exact sealing.sale _ _ (valid.shift sound pos)

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
