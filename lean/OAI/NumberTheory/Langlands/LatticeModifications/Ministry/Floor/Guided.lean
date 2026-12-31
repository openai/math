module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Holding
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Reins
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Escort

/-!
# Guided months

Calibrate also the unary prices across a ramp.
Here we supply the road sponsor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : Roster} {B : Wall.Shape r} {v : Arena B M}

namespace Floor

structure Guided (Q : Floor v.wheel h e) (paint : Worth.Paint S v.wheel)
    (f : Frame Ω v.turret) (θ : e.O.Prices v.m.Q) (k : v.Pick) (u : e.O.Sale)
    {x : Pod B M} (i : v.Ramp x) (π : e.P.O.Prices x.P) (d : Bool) (c : Caller x L)
    : Prop extends Q.Holding paint f θ k u where
  ventures : e.Ventures v.m θ π i.map d
  heading : x.edict.head.Valid x.F
  reins : Q.Reins π d c


namespace Guided
variable {Q : Floor v.wheel h e} {paint : Worth.Paint S v.wheel}
  {f : Frame Ω v.turret} {θ : e.O.Prices v.m.Q} {k : v.Pick} {u : e.O.Sale}
variable {x : Pod B M} {i : v.Ramp x} {π : e.P.O.Prices x.P} {d : Bool} {c : Caller x L}
variable (g : Q.Guided paint f θ k u i π d c)
variable {w : Qty} {b : x.P.Yaw}

include g

lemma wing_live (l : x.edict.head.live w b) :
    e.P.O.Live ((Q.unary d).annual.ink w) (yawRate π b) := by
  have w' : x.F.White w := (g.heading.bright l).1
  let z := qr (x.edict.head.label w b)
  have s : x.P.Silver z := l.2.1
  have fits : π.Fits z := by
    refine ⟨?_,fun _ => s.2.1,s.2.2⟩
    change e.P.O.wide (π.pigment (x.edict.st.here w))
    rw [g.reins.ink]
    rw [g.reins.face] at w'
    exact (g.paid.good d).extensive w' le_rfl
  rw [← g.reins.ink]
  exact g.reins.prices.live fits

lemma fee (b) :
    rate θ (i.map.yaw b) = e.via d (yawRate π b) := by
  unfold rate
  rw [g.ventures.ramp.good.cost_yaw g.mount.healthy]
  exact g.ventures.read _

lemma aperture_zero (supp : x.F.supports w) :
    θ.pigment (i.map.wd (x.edict.st.here w)) =
      (Q.month paint f θ k u).q.shape (v.st.here w,0) := by
  change _ = paint (v.st.here w,Drift.limitHom _ 0)
  rw [g.ventures.ramp.wd,g.pigment,map_zero]
  change θ.pigment (v.m.nominal (x.F.extendTo v.F (qr (x.F.pack w)),0)) = _
  rw [x.F.extendTo_qr,supp.extendTo_pack]
  rfl

theorem road (l : x.edict.head.live w b) :
    ∃ j : Arena.ImportRoad (Q.month paint f θ k u),
      j.Good i c w b ∧ j.Sponsors c w b := by
  have h := g.wing_live l
  have wide : e.P.O.wide (π.pigment (x.edict.st.here w)) := by
    rw [g.reins.ink]; exact h.wide
  have n : 0 ≤ x.edict.st.here w :=
    fun _ => Rat.cast_nonneg.mpr ((g.heading.bright l).1.nonneg _)
  obtain ⟨p,q,a⟩ := g.ventures.lane g.paid.eagle g.panels n wide
  obtain ⟨mix,r,_⟩ := a u g.profit.usable
  rw [g.reins.ink] at r
  refine ⟨⟨S.clock.Pigment,e.P.O,e.road u d p q,⟨(Q.unary d).annual.ink w,yawRate π b⟩⟩,
    ⟨(g.paid.good d).sound,g.reins.dim,mix,h,r.trans (g.aperture_zero l.1),(g.fee b).symm⟩, ?_⟩
  intro Y z hz
  have lic := g.inherits d z ((Q.unary d).annual.ink w) (yawRate π b)
    (hz.mono fun _ => g.reins.win _ l) p q
  exact ⟨lic.earns,fun a ha le => (lic.raises a ha le).imp fun _ k => ⟨k.1,k.2.1⟩⟩

end Guided
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
