module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Gust
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Poster.Lobby
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spectrum.Spectrum
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Broach

/-!
# The fare difference at a pure ticket

Counts in each of the two readers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

private lemma price {D : Type} (b : Office B D) (s : Station I)
    (p : Sheet B.N D) (m : I → Marker) (c d : ℝ)
    (recall : Reckoning s b.lamp p.tag.width (Office.forms _ p.box))
    (quote : b.duo.Quote s p.tag.width p.tag.yaw c)
    (stamp : Marked s m p) (mass : HasMass s m p.box d) :
    Tendsto (b.price p) s.U.f (𝓝 (c*d)) := by
  let g : Stamping p.box := fun i _ => m i
  have v : Stamping.Valid s g :=
    stamp.badge.mono fun _ h j => ⟨h.1 j,h.2.1.1,h.2.2⟩
  refine recall.rate quote v ?_
  have e : Stamping.mass s g = fun i => weight B p.box i * s.unit m i := by
    funext i
    unfold weight
    rw [Finset.sum_mul]
    rfl
  rwa [e]

namespace Poster
variable (o) (p : Poster x w)
include o

lemma rules : o.till.Rules x.wharf.st p.notice :=
  o.awards.unary.rules
    ⟨(p.unary o).swarm o.awards.pad p.white,(p.lit o).2⟩

lemma imprint : Marked (xst x) w.left.mark p.notice := by
  obtain ⟨⟨a,b,c⟩,⟨d,e⟩,f,g⟩ := p.unary o
  exact ⟨⟨a,b,c⟩,⟨d,e⟩,f,g⟩

lemma audit :
    Reckoning (xst x) U p.width (Office.forms _ p.notice.box) :=
  o.awards.reckon ((p.imprint o).swarm le_rfl p.white) (p.rules o).auth

lemma returnNotice [Serre.Available.{0}] (c : ℝ)
    (priceTag : o.D.Quote (xst x) p.width 0 c) :
    len _ (o.hearer.obj p.notice) = c * p.seedRank := by
  rw [← p.yaw] at priceTag
  exact tendsto_nhds_unique (p.rules o).tendsto_price
    (price o.till (xst x) _ _ _ _ (p.audit o) priceTag (p.imprint o) (p.revenue o))

end Poster

open Peak.Arena

namespace Opera

variable (o)
include o

lemma laws : o.P.spectrum.Laws Envelope.selection o.P.edict := o.awards.polish

lemma valuable [Serre.Available.{0}] (s : Sheet v.machine.N v.Yaw) (l : Lit v.st v.head s) :
    Valuable v.st v.head s :=
  l.valuable (s := v.st) le_rfl o.credit.basic.heading

lemma rules [Serre.Available.{0}] (s)
    (l : Lit v.st v.head s) :
    o.P.spectrum.Rules Envelope.selection v.st s :=
  o.laws.rules (o.valuable s l)

lemma seedRank (p : Poster x w) :
    PIT.rank v.machine v.st.U (w.context o.p o.z p.s).pre.box = p.seedRank := by
  apply Tendsto.limUnder_eq
  have sat := o.ready.satellite.tends
  change Tendsto _ _ (𝓝 (PIT.rank B y.wharf.st.U w.satellite.box)) at sat
  rw [o.clear.unit] at sat
  have l := p.kernel o |>.tends
  have left : Tendsto Prod.snd v.st.U.f x.wharf.st.U.f := by
    rw [← o.left.uf]; exact v.turret.snd _
  have right : Tendsto Prod.snd v.st.U.f y.wharf.st.U.f := by
    rw [← o.right.uf]; exact v.turret.snd _
  have g := (l.comp left).mul (sat.comp right)
  rw [mul_one] at g
  exact g.congr fun i => (weight_mul B p.seed.box w.satellite.box i.2).symm

lemma areaLimit : Tendsto o.P.spectrum.totalWeight v.st.U.f (𝓝 (area o.P)) := by
  let k := v.U.prodFst v.wheel.U
  obtain ⟨c,h⟩ := o.laws.bounded
  have h : ∀ᶠ i in v.U.f, ∑' j, o.P.area i j ≤ c := k.eventually_iff.mp h
  exact (tendsto_bounded ⟨c,h⟩
    (Eventually.of_forall fun _ => tsum_nonneg fun _ => (o.P.pos _ _).le)).comp k.tendsto

end Opera

variable [Serre.Available.{0}]

namespace Ticket

variable (t : Ticket o) (p : Poster x w)

lemma houseRules :
    o.P.spectrum.Rules Envelope.selection v.st (t.playbill p) :=
  o.rules _ (t.face p).source

lemma returnProgram (d : ℝ)
    (priceTag : ∀ j, (o.P.office j).duo.Quote v.st (t.program p).tag.width (yaw v t.a) d) :
    len _ (o.P.reader.obj (t.program p)) = area o.P * (d * p.seedRank) := by
  have h := o.rules _ (t.programLit p)
  have g := o.ready.joint_global o.sibling o.P.bids p.s
  have stamp := g.toOK.marked_mul (t.libretto p.q).ok.toParcel (g.use _ (t.libretto p.q).ok)
  have swarm := (o.valuable _ (t.programLit p)).swarm
  rw [← t.pitch p] at priceTag
  refine h.len_of_price (fun j => price _ v.st _ _ _ _
    (o.awards.reckons j swarm (h.individual j).auth) (priceTag j) stamp ?_) o.areaLimit
  rw [← o.seedRank p, ← mul_one (PIT.rank ..), ← p.one, ← t.value]
  exact g.toOK.hasMass.mul (t.libretto p.q).ok.toParcel

end Ticket

theorem Poster.gate (o : Opera x y v U w) (p : Poster x w) (pure : p.Pure) :
    Tendsto (fun t => t.mass⁻¹ * len _ (o.P.reader.obj (t.program p))) (crowd o)
      (𝓝 (len _ (o.hearer.obj p.notice))) := by
  obtain ⟨b,hb,e⟩ := pure
  obtain ⟨c,z,k,f,t⟩ := o.pay b hb
  rw [p.returnNotice o c (e.symm ▸ k)]
  apply ((t.comp (crowds o)).mul_const p.seedRank).congr'
  filter_upwards [(crowds o).eventually f] with t h
  have a : (t.program p).tag.width = filled x y o.L t.a b := by
    change (t.playbill p).tag.width = _
    rw [t.width,e,Opera.extraWidth,o.clear.pure_y,Opera.load,filled,sub_smul,add_smul]
    abel
  rw [← a] at h
  rw [t.returnProgram p _ h]
  simp only [Function.comp_apply,Ticket.mass]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
