module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Transmission
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KeystoneLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Kit
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Splash
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Appointment.Vehicle.Rapids
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneClear
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Filing
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Partners
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastAssay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Verify
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# Peak clearing: solve after the thaw using the diagonal current

P4 `peak:tester`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

variable {t : Term v.Years v.Yaw} {c : Challenge v.machine t}

/-- Profile of annual fees is a permissible noise budget at the marker: eta-small at each
picker, by using the receipt estimate at live fees. -/
private lemma quiet (veh : a.Vehicle)
    {x : TestCase v.machine v.Yaw}
    (h : c.Placed P.edict x)
    (s : ∀ u, c.Preview v.st (P.office u) (x.caster.sheet v.machine) x.stamp.mark) :
    v.Quiet x.stamp.mark (P.noise c x) := by
  intro u
  simp_rw [Envelope.price]
  exact s u _ _ _
    (veh.valid_locks (h.start.markedFee h.ready))
    (fun j => veh.valid_locks ((h.port j).markedFee h.ready))
    (fun k => veh.valid_locks ((h.dest k).markedFee h.ready))

/-- Diagonal choice with issueable price. -/
private lemma settle [Serre.Available.{0}]
    {d : v.Dew} (h : P.Flows d)
    (veh : a.Vehicle) (vc : c.Valid P.edict) (pass : c.Passes P.edict d.shift P.crew)
    {A} (r : Usage v.st.U v.st.K v.F P.edict.roles A) :
    ∃ (s : Stair v.machine), s.Ready v.st P.edict.roles A ∧ c.Hosted P.edict s ∧
      ∃ w, s.Cash v.st w ∧ v.head.lab (w+t.tag) = 0 ∧ (w+t.tag).width = 0 ∧
        P.Current s.stamp.mark (w+t.tag) (P.noise c (s.sample w)) := by
  obtain ⟨s,r,hst,p⟩ := pass.stair veh.bond.basic vc r
  have tw : Dew.Twin v t.tag t.tag :=
    ⟨vc.start.approaches.supports, vc.start.approaches, rfl⟩
  let δ := fun k => P.noise c (s.sample (d.shift t.tag k))
  have q : ∀ᶠ k in atTop, v.Quiet s.stamp.mark (δ k) := by
    filter_upwards [p] with k pk
    have cash := d.cash r tw.support k
    have pl := hst.place veh.bond.basic vc cash (d.hot ..)
    exact quiet veh pl fun u => (veh.polish.pickLaws u).preview le_rfl
      veh.bond.basic.heading vc pl (pk cash _ ⟨u,rfl⟩)
  obtain ⟨k,l,cash,p⟩ := (v.turret.long.and ((d.cash_thaw r tw.support).and
    (h _ δ q _ _ tw))).exists
  refine ⟨s,r,hst,_,cash l,d.annul tw l,d.collapse tw l,?_⟩
  rw [← Envelope.thaw]
  exact p l

private lemma backs
    (veh : a.Vehicle) (u : v.Pick) {p q f}
    (g : P.edict.program.Go false p q f) :
    ∀ᶠ y in v.st.U.f, Challenge.backs P.edict.region f y (u y.1) := by
  have ok : P.edict.loom.guard.Good P.edict.loom.U :=
    veh.bond.basic.guard.mono fun _ h => h.1
  exact Filter.Eventually.mono (Loom.legal ok g).1 fun _ e => e _

private lemma live [Bakery.Kit] (g : a.Ground n) (veh : a.Vehicle)
    (vc : c.Valid P.edict) (x : TestCase v.machine v.Yaw) (u : v.Pick)
    (disj : apartFrom v.st x.caster.text t.text)
    (port : ∀ j, MarkedFee v.st v.head (x.caster.sheet v.machine * c.port j))
    (dest : ∀ j, MarkedFee v.st v.head (x.caster.sheet v.machine * c.dest j))
    (copy : P.Copy x.stamp.mark (x.caster.tag + t.tag) (together x.caster.text t.text))
    (cur : P.Current x.stamp.mark (x.caster.tag + t.tag) (P.noise c x)) :
    ∀ᶠ y in v.st.U.f, (c.request (P.office u) x.caster.tag.yaw).Live
      P.edict.region x.caster.text y := by
  have b := veh.bond.basic.bank
  obtain ⟨auth,s⟩ := copy.ticket veh b
  filter_upwards [b,disj,cur.free u (copy.root auth), s,
      eventually_all.mpr fun j => veh.covers g (port j) u false,
      eventually_all.mpr fun j => veh.covers g (dest j) u true,
      eventually_all.mpr fun j => backs veh u (vc.aim j),
      eventually_all.mpr fun j => eventually_all.mpr fun k => backs veh u (vc.via j k)]
    with y by_ dy fy sy py ly ay vy
  exact ⟨by_,veh.furnished _ _,dy,⟨fy,sy⟩,py,ly,ay,vy⟩

private lemma offerSwitch [HarborCore] (veh : a.Vehicle)
    (x : TestCase v.machine v.Yaw)
    (copy : P.Copy x.stamp.mark (x.caster.tag + t.tag) (together x.caster.text t.text))
    (cur : P.Current x.stamp.mark (x.caster.tag + t.tag) (P.noise c x))
    {o : c.Offer P.edict.region x.caster.text}
    (bk : o.Backed)
    (win : ∀ u, ∀ᶠ y in v.st.U.f, o.Wins (c.request (P.office u) x.caster.tag.yaw) y) :
    P.edict.Switch (x.caster.tag + t.tag) o.pulse := by
  refine cur.switch veh copy (copy.ticket veh veh.bond.basic.bank).1 _
    (Pulse.IssuedAt.uses (.of_forall bk.pulse)) ?_
  intro u
  refine ⟨fun y => o.bid y (u y.1), (win u).mono ?_, .of_forall fun _ => rfl⟩
  intro y w
  rw [Envelope.price]
  exact ⟨w.paid.1,w.paid.2.1,w.loss⟩

variable [Serre.Available.{0}] [Bakery.Kit] [HarborCore] [BidLaw]

/-- Fundamental step: after-diagonal configuration with caster price allowing exactly the
fee shortage, and usable fees throughout. Maker then both provides pulse (from the
criterion on loss) and fills at the cost of low residuals only. -/
private lemma file {d : v.Dew} (flows : P.Flows d)
    (g : a.Ground n) (veh : a.Vehicle)
    (vc : c.Valid P.edict) (pass : c.Passes P.edict d.shift P.crew) :
    c.Filed P.edict True := by
  intro A r
  obtain ⟨s,r,hst,w,cash,even,zero,cur⟩ := settle flows veh vc pass r
  obtain ⟨maker,mk⟩ := BidLaw.maker c
  let x := s.sample w
  have ok := r.trial _ cash
  have use := hst.start.start _ cash
  rw [Term.sheet_use] at use
  obtain ⟨term,ink⟩ := ok.inked_term vc.start use
  have copy : P.Copy _ _ _ := ⟨zero,term,ink⟩
  have ss := vc.start.approaches.supports
  have port j :=
    ((hst.port j).sees veh.bond.basic cash ss (.inr even) (vc.port j)).markedFee ok
  have dest j :=
    ((hst.dest j).sees veh.bond.basic cash ss (.inr even) (vc.dest j)).markedFee ok
  let o := Challenge.offer maker P.edict.region x.caster.text (P.bills c w.yaw)
  have bk : o.Backed := mk.backed _ _ _
  have win (u) : ∀ᶠ y in v.st.U.f, o.Wins (c.request (P.office u) w.yaw) y :=
    (live g veh vc x u (TestCase.caster_apart use) port dest copy cur).mono fun _ hy =>
      mk.wins _ _ _ _ _ hy rfl
  exact ⟨_,ok.caster, TestCase.caster_apart (r.start _ cash), fun _ => even, o.pulse,
    offerSwitch veh x copy cur bk win, o.lift,
    fun j => ⟨veh.fires g (port j) fun u => (win u).mono fun _ h => h.lift j,
      .of_forall (bk.lift j), .of_forall fun _ _ _ _ => trivial⟩,
    fun j => veh.fires g (dest j) fun u => (win u).mono fun _ h => h.change j⟩

private lemma casting [CurrentLaw]
    (g : a.Ground n) (iss : a.Issued) (veh : a.Vehicle) (r : P.edict.Rise) :
    P.crew.Ready P.edict := by
  obtain ⟨d⟩ := dewy g.mount veh.bond.basic.heading
  have h := CurrentLaw.flows d g iss veh
  have p := Envelope.partners h veh
  refine ⟨veh.bond.basic,r,p.turns.toSwitching,?_,d.shift,d.near P,fun _ _ vc pass =>
    ((file h g veh vc pass).reversed veh.bond.basic p vc).toReversal⟩
  rintro _ ⟨u,rfl⟩
  exact (veh.polish.pickLaws u).verified le_rfl veh.bond.basic.heading

end Arena

theorem casting [Bakery.Kit] [HarborCore] [BidLaw] [CurrentLaw] : CastingLaw where
  ready := Arena.casting

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
