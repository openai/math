module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Transmission
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Burst
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Verify
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Wheel.WheelYear

/-!
# Peak Axis: Fueled → Rise
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter PIT.Forge
open scoped Topology


variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

private theorem burst (b : a.Ground n) (h : P.Fueled n) : Surges P.edict P.Clears := by
  intro z pos
  obtain ⟨p,θ,h,-,lab⟩ := h z pos
  obtain ⟨l,d⟩ := b.early
  exact ⟨p, θ, ⟨h.axis, h.early, fun _ => ⟨_, Wheel.morning (R:=v.turret) d⟩,
    fun E he => .of_one (h.coarse E he)⟩, lab⟩

private theorem funded (h : P.Fueled n) : Resourced P.edict n := by
  intro z pos
  obtain ⟨p,θ,h,n,lab⟩ := h z pos
  exact ⟨p,θ,n,lab,h.stocks,h.toBacks⟩

private theorem cures [Serre.Available.{0}] [HarborCore] (iva : a.Vehicle)
    (rise : P.edict.Rise P.Clears)
    (d z) (pr : v.m.Q.Protected (qr z) d) :
    P.crew.Cure P.edict (v.bill d) z := by
  have eff := iva.bond.accord.eff d
  refine ⟨eff, fun t pos r b mr bk A sp x nor => ?_⟩
  obtain ⟨l,ok,u,y,lab,cl⟩ := rise t pos r b mr bk A sp x nor
  refine ⟨l, ok, u, y, lab, ?_⟩
  filter_upwards [((v.m.Q.open_protected d).preimage continuous_qr).mem_nhds pr]
    with z' pr'
  rintro _ ⟨k,rfl⟩
  obtain ⟨_, ward⟩ := iva.ward k
  have write := HarborCore.write ward iva.bond.basic (P.approves k)
  exact write.laws.late le_rfl iva.bond.basic.heading ⟨_,_,ok⟩
    (write.late l _ _ ⟨_,_,ok⟩ eff (cl d z' pr' k))

theorem axis [WheelLaw] [BurstLaw] [HarborCore] [FuelLaw] : AxisLaw where
  rise b issued iva := by
    have h := FuelLaw.fueled b issued iva
    have rise := (burst b h).rise iva.bond.basic
    refine ⟨(funded h).gridRenew iva.bond.basic, ?_, cures iva rise⟩
    intro z pos r b mr bk A sp x nor
    obtain ⟨l,o,u,y,t,-⟩ := rise z pos r b mr bk A sp x nor
    exact ⟨l,o,u,y,t,trivial⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
