module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Office
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.RefrainAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Booth.Cashier
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue

/-! Revenue along an echo. -/

public section
namespace OAI.NumberTheory.Langlands
open LatticeModifications Emission Teller Wall Lab Venue Supply
open ArithmeticShtukas.Tyrol

variable [Serre.Available.{0}]
    {I J : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {V : UFrame J} {F : Face}
    {r : V.Reindex U} {m : T.Records} {p : x.Wide}
    {R : Roster} {S : Wall.Shape R} {P : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit ((copybook m r).station V F)
      ((x.pull r).wide (fun i => p (r i)) (copybook m r)) P}
    {b : x.Buttons} {n : ℕ → ℕ}
    [BareLaw] [RefrainLaw] [OfficeLaw]
    [BookLaw] [DayLaw] [SealLaw] [DepositLaw]

set_option backward.isDefEq.lazyProjDelta false

lemma LatticeModifications.Teller.Deposit.echo_fee (d : D.Fits b n) (e : E.Fits (b.pull r) n)
    (a : D.Refrain r E) {s} (h : P.dir.Eligible s) :
    ((bareDepot K .direct).echo x r F m).collect 1 (E.asBooth.fee s) =
      D.asBooth.fee s := by
  obtain ⟨_,u⟩ := d.booth.office
  obtain ⟨_,v⟩ := e.booth.office

  have st := staffed u.bareBench
  have st' := staffed v.bareBench
  have through := (v.valid.tender s).through v.valid.license
    (v.drawer h) st'
  have w : E.asBooth.bare.Through ((Route.id F) (orth F).base) (E.asBooth.fee s) :=
    through
  have g : x.Again r b n F m := ⟨d.age,e.age⟩
  have j := ((BareLaw.valid K .direct).replayed g).tender st st'.here w
  exact j.unique u.bareReady st'.here w (RefrainLaw.reissued d e a _ _ s h)

end OAI.NumberTheory.Langlands
