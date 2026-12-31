module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Mix.Brew
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Check.DeckView
public import OAI.NumberTheory.Langlands.LatticeModifications.Brass
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Mix.DawnX
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Mix.DawnY
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Twins.Finish

/-! # Payoffs of a mixture -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
open PIT Supply Wall Cache Emission Peak Rees Teller _root_.CategoryTheory

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {D : Collar h p S}
variable {b : x.Buttons} {n : ℕ → ℕ}
open LongBridge Lane Kiosk

variable {Z : Type}

namespace Die

variable [GeneralizedBooleanAlgebra Z] {t : Trolley h Z}
variable {v : Arena S (x.machine m)}

namespace Mix
variable {d : D.Die t} {w : D.Gears b n} {u : h.Hull Z}
variable (k : d.Mix w u)


variable [DayLaw] [Forge.DialLaw] [GridLaw] [Forge.WheelLaw]
    [KrillLaw] [DepositLaw] [CastLaw]
    [CanvasLaw] [PackLaw] [Test.RFLaw]
    [ScannerLaw] [ResinLaw]
variable {e : D.Receivers} (check : e.OK)
-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
include check

theorem s : k.pair.SGamma e.gy.rep (cutout w.px.bare e.θy.rep u.S) := by
  obtain ⟨_,g,l⟩ := check.2.clear k.sunriseY
  let : Fintype w.px.deck.σ := inferInstanceAs (Fintype F)
  exact k.pair.left_daylit e.θy.rep (k.accepts w.qx.good.deck).1
    e.gy.rep w.px.bare u.S g l

variable [BondLaw]
theorem tLeg (a) (o : w.Admitted t d.margin a) :
    k.pair.TGamma e.gx.rep a ((u.T (w.py.bare.f.obj a)).post e.θx.rep) := by
  obtain ⟨_,g,l⟩ := check.1.clear (k.sunriseX a (fun _ => o))
  exact k.pair.right_daylit e.θx.rep (k.accepts w.qy.good.deck).1
    D.dx.metal_good a _ (k.open_x a _) e.gx.rep _ g l

end Mix

variable [DayLaw] [Forge.DialLaw] [GridLaw] [Forge.WheelLaw]
    [KrillLaw] [DepositLaw] [CastLaw]
    [CanvasLaw] [PackLaw] [Test.RFLaw]
    [ScannerLaw] [ResinLaw]
    [BondLaw]

theorem Retained.issue {u : h.Hull Z}
    {d : D.Die t} {w : D.Gears b n} {e : D.Receivers}
    (g : d.Retained w) (c : Collateral t u) (check : e.OK) :
    Nonempty (Clasp e w t u d.B d.margin d.aperture) := by
  obtain ⟨_,_,_,r,l,m,z⟩ := g.chartered
  let k : d.Mix w u :=
    ⟨_,_,_,c.voucher.some,g.equipped.1.paidEye.some,g.equipped.2.paidEye.some,
      g,r,l,m,z,c⟩
  exact ⟨⟨k.pair, k.both, (k.accepts w.qx.good.deck).1, (k.accepts w.qy.good.deck).1,
    fun _ => k.yHot, k.s check, k.tLeg check⟩⟩

end Die
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
