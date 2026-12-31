module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Sovereign.Imperial
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canonical
public import OAI.NumberTheory.Langlands.LatticeModifications.CargoAuth
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BroadcastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.CareerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.CloseTravel
import OAI.NumberTheory.Langlands.LatticeModifications.Day.SmelteryDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.PolicyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.TenancyClosure
import OAI.NumberTheory.Langlands.Price.BrodyProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.AuditClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Irrigate
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Spritzer
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.EarnCargo

/-!
# Cargo authority at Day

Closure.

The authority is conditional in the following way: concerned only
with running where provided with wages with valid tenancy. Even at
Day, no assumption of having such wages (or of specific Chow data
for that criterion) is needed here. To actually use the authority,
one still needs a wage source—and will want to pick the Chow data, etc.,
accordingly. See wage/stationary methods.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open ArithmeticShtukas
open _root_.Filter Wall AG AG.Space
open scoped AG.Concrete LatticeModifications.Concrete OnPeak

public theorem cargoAuth [DayKit] [MintLaw] :
    ∀ᶠ t in Day.daytime, ∀ p : Nat.Primes, t.S.Strong p →
      ∀ e (l : t.S.Scope p)
        [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
        [MarkActionLaws p l.ground.k t.S.n t.S.Emb] [WTProgram (l.roster Unit)]
        [Orientation l.ground.k] [ChainOrientation p l.ground.k t.S.n t.S.Emb]
        [TileOrientation p l.ground.k t.S.n t.S.Emb]
        (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p)),
        ∀ g : Sovereign, g.Imperial → h.tape.CargoAuth (t.W.fleet p) ⟨t.c, g⟩ := by
  let := Mountain.travelKit
  let := Beacon.policyLaw
  let := Persona.careerLaw
  let := Persona.leaseLaw
  let := Price.brody_closed
  let := Mizzle.Banco.auditor_closed
  let := Mizzle.water
  let := Mizzle.spritzer
  filter_upwards [mail, smeltery, eventually_r Closure.broadcasts] with t inbox coal signal
  intro p strong e l _ _ _ _ _ _ _ _ war g imperial
  exact Persona.cargoAuth_of_mail (inbox p strong e l war g imperial)
    t.hd (signal _ t.r.flowsInto_citrus t.S) (coal p strong e l war)

end OAI.NumberTheory.Langlands.LatticeModifications.Day
