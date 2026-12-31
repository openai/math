module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Envelope.Tributary

/-!
# The challenge noise profile in the current

P4 `peak:tester`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology
open scoped Ac

section
variable {I D : Type} {M : Machine I} {t : Term I D} (c : Challenge M t)

/-- Annual shortage keyed by mask and bill (definitionally
`Quote.shortage` on that bill). -/
def shortage (r : Region M) (X : I → Tokens) (i) (u : M.Mask i) (b : c.Bill i) :=
  let map {p q} (f : MX M p q) :
      Mor (b.lamp.eval (M.value p i)) (b.lamp.eval (M.value q i)) :=
    b.lamp.eye.map (f.fire i u)
  let claim (p : Batch M.N) (w : PIT.Chart b.lamp) : Sb (b.lamp.eval (M.value p i)) :=
    chartPacket w (p i) (padlock r p i)
  let aim := bipro.lift fun k => map (c.head X k)
  let via := bipro.matrix fun k j => map (c.shaft X j k)
  let cut := aim.pull (via.push (Sb.prodPi fun j => claim (c.spoke X j) (b.port j)) ⊔
    Sb.prodPi fun k => claim (c.tip X k) (b.low k))
  b.lamp.ν ((claim _ b.high).defect cut)

lemma shortage_quote (r) (X : I → Tokens) (i) (q : c.Quote) :
    shortage c r (fun _ => X i) i (q.v.mask i) (q.bill i) = q.shortage r X i := rfl
end

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

variable {t : Term v.Years v.Yaw} (c : Challenge v.machine t)

namespace Envelope
variable (P)

def bills (w : v.Yaw) : c.Bills := fun y i => {
  lamp := P.ray y i
  high := P.spectrum.chart y i (w + t.tag.yaw) false
  port j := P.spectrum.chart y i (w + (c.port j).tag.yaw) false
  low k := P.spectrum.chart y i (w + (c.dest k).tag.yaw) true
}

def noise (x : TestCase v.machine v.Yaw) : v.Noise :=
  fun y i => shortage c P.edict.region (fun _ => x.caster.text y) y i (P.bills c x.caster.tag.yaw y i)

lemma price (x : TestCase v.machine v.Yaw) (u : v.Pick) (y) :
    P.noise c x y (u y.1) =
    (c.request (P.office u) x.caster.tag.yaw).shortage P.edict.region x.caster.text y :=
  shortage_quote c P.edict.region x.caster.text y (c.request (P.office u) x.caster.tag.yaw)

lemma thaw (d : v.Dew) (s : Stair v.machine) {k} (l : v.turret.Long k) :
    (fun y => P.noise c (s.sample (d.shift t.tag (k y.1))) y) =
    P.noise c (s.sample (d.thaw t.tag l)) := rfl

end Envelope
end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
