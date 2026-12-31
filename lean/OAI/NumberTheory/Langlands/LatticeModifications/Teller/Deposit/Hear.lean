module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Itinerary
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Echo

import OAI.NumberTheory.Langlands.LatticeModifications.AngleProof
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.SaleTriangle

/-!
# Following up the bill

Echo from one paying airport to another at a flight.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open Lab Wall PIT Emission Supply DG

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {x : Years K T}
  {U : UFrame I} {p : x.Wide} {b : x.Buttons} {j : ℕ → ℕ}
  {R R' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'}
  {F G : Face} {m n : T.Records} {P : Counter S F} {Q : Counter S' G}
  {D : Deposit (m.station U F) (x.wide p m) P}
  {E : Deposit (n.station U G) (x.wide p n) Q}
  {f : Counter.Map P Q} {r : ℝ}
  {w : Plank P.ι} {z : Plank Q.ι}

abbrev receipt (D : Deposit (m.station U F) (x.wide p m) P)
    (w : Plank P.ι) (y : D.berth.Coin) :=
  y.log (A := D.concourse w) (.id _) (.id _)

lemma Airway.seed_id (a : D.Airway D (.id _)) : a.seed = Graph.Map.id _ := by
  unfold seed Years.Painting.slide
  refine Eq.trans ?_ (Graph.Map.box_id ..)
  exact congrArg₂ Graph.Map.box (Hedge.Includes.refl_graph_teller _)
    (relief.ext (funext fun d => DFunLike.congr_fun (Counter.Map.yaw_still a.left) d))

variable [TowerLaw] [Berth.HangarLaw]

theorem Airport.receipt_view (l : D.Airport b j) (u : P.Runway w) (y : D.berth.Coin) (c) :
    (D.receipt w y).AirlineView c (F.light j) 1 := by
  have i := l.liftOff.itinerary l l
  have h := i.view w u y c
  unfold Airway.office at h
  rw [i.airway.seed_id,Counter.Map.route_id i.airway.left] at h
  exact h

open Scene.Passbook

variable [BookLaw] [SealLaw] [Price.InitialAPI]

/-- Recovery bridge. The original object, **at the office of
the later desk**, to that desk's paying seal. Requires
compatible runway cones (always possible). -/
theorem Itinerary.follow (i : D.Itinerary E b j f r)
    (u : P.Runway w) (v : Q.Runway z) (s : f.route.Safe w.cone z.cone)
    (y : E.berth.Coin) (c) :
    (i.airway.office w y).Relay (E.receipt z y)
      i.airway.seed f.route (.id _) r c := by
  have a := i.view w u y c
  have k := i.tgt.receipt_view v y c
  have b := k.staffed.license s
  have t := k.toValid.license
  have j : (Q.dir.cabin w.cone f.route).Pass (Q.dir.cabin z.cone (.id _))
      f.route (.id _) :=
    ⟨a.valid.direction.zero,rfl,s,(Direction.Pass.refl Q.dir).finance,rfl⟩
  refine ⟨j,a.pos,a.ready,a.staffed,b,?_,fun e =>
    k.toValid.through_pass j a.valid.direction k.staffed e,?_⟩
  · apply (a.ready.soldAt_pre b t i.airway.seed k.receipt).mpr
    rw [mul_one]
    exact a.receipt
  · intro x e
    rw [Desk.Hom.script_id]
    exact (a.ready.tender_pre b t i.airway.seed
      (a.valid.register.through_old e) (k.toValid.tender x)).mpr
      (a.toValid.tender x)

namespace LiftOff

variable (e : D.LiftOff E f r) (l : D.Airport b j) (t : E.Airport b j)
    (u : P.Runway w) (a : D.Airway E f) (x' : D.berth.Coin) (y : E.berth.Coin)
include e l t u

theorem bill (c) :
    ∀ d, (P.dir.cabin w.cone (.id _)).Eligible d →
      (a.office w y).issue c (a.hom.script d) = (D.receipt w x').issue c d := by
  have i := l.liftOff.itinerary l l
  have h := fun d => i.persists u x' t e (.inl ⟨rfl,rfl⟩) y a c (a := d)
  unfold Airway.office at h
  rw [Counter.Map.route_id i.airway.left,i.airway.seed_id] at h
  exact h

theorem relay (v : Q.Runway z) (s : f.route.Safe w.cone z.cone) (c) :
    (D.receipt w x').Relay (E.receipt z y) a.seed f.route a.hom r c := by
  have h := (e.itinerary l t).follow u v s y c
  have g := a.pass w.cone (.id _)
  refine { h with pass := ⟨h.pass.zero,g.at_zero,s,g.finance,rfl⟩, through := ?_, tender := ?_ }
  · intro _ b
    simpa only [Desk.Hom.script_id] using h.through (b.pass g)
  · intro _ b
    rw [← e.bill l t u a x' y _ _ b]
    simpa only [Desk.Hom.script_id] using h.tender (b.pass g)

end LiftOff

structure Hear (D : Deposit (m.station U F) (x.wide p m) P)
    (E : Deposit (n.station U G) (x.wide p n) Q)
    (b : x.Buttons) (j : ℕ → ℕ) (f : Counter.Map P Q) (r : ℝ) : Prop where
  source : D.Airport b j
  target : E.Airport b j
  incl : f.Incl
  dim : F.light j = G.light j
  signal {w : _} : P.Runway w → ∃ z, Q.Runway z ∧
    ∀ y y', (D.receipt w y).Echoes (E.receipt z y') f.route
      (incl.good.deskHom target.fits.healthy) r

theorem LiftOff.hear (e : D.LiftOff E f r)
    (l : D.Airport b j) (t : E.Airport b j) :
    D.Hear E b j f r where
  source := l
  target := t
  incl := (e.airway l t).incl
  dim := by unfold Face.light; rw [e.rise.slots]
  signal u := by
    have a := e.airway l t
    obtain ⟨z,_,v,s⟩ := u.next a.right.runway a.right a.incl
    exact ⟨z,v,fun y y' => echoes (e.relay l t u a y y' v s)⟩

variable [MintLaw]
  {R'' : Roster} {S'' : Wall.Shape R''} {H : Face} {o : T.Records}
  {U' : Counter S'' H} {Z : Deposit (o.station U H) (x.wide p o) U'}
  {g : Counter.Map Q U'}
  {s : ℝ}

omit [BookLaw] [Price.InitialAPI] [SealLaw] in
theorem Hear.next (h : D.Hear E b j f r) (k : E.Hear Z b j g s) :
    D.Hear Z b j (g.comp f) (r*s) where
  source := h.source
  target := k.target
  incl := k.incl.comp h.incl
  dim := h.dim.trans k.dim
  signal u := by
    obtain ⟨z,v,a⟩ := h.signal u
    obtain ⟨_,w,d⟩ := k.signal v
    refine ⟨_,w,fun y y' => ?_⟩
    rw [Counter.Map.route_comp _ h.target.fits.healthy,
      k.incl.good.deskHom_comp h.incl.good h.target.fits.healthy k.target.fits.healthy]
    exact (a y h.target.cash).next (d _ y')

open _root_.Filter _root_.Topology Euler Film
open scoped CoeffNorm

omit [MintLaw] in
/-- Through paid travels to any terminal receipt. Endpoint result;
the Echoes used are realized through iterated lift steps. -/
theorem Itinerary.overhear (i : D.Itinerary E b j f r) (k : E.Hear Z b j g s)
    (u : P.Runway w) (x' : E.berth.Coin) (y : Z.berth.Coin)
    (c : Seal.Mode) (X : ((D.concourse w).sec c).C.Obj) :
    ∃ v : Filter y.till.home.C.Obj, v.NeBot ∧
     (∀ z ∈ w.cone.ctube, Tendsto (y.till.home.P.fare (g.route (f.route z))) v
       (𝓝 ((r*s) • ((D.concourse w).sec c).P.fare z X))) ∧
     ∀ a, (Q.dir.cabin w.cone f.route).Eligible a →
       Tendsto (fun Y => watch (g.route.comp f.route)
         (y.till.register.read ((k.incl.good.deskHom k.target.fits.healthy).script a) Y))
         v (𝓝 (((r*s : ℝ) : ℂ) • (i.airway.office w x').film c (G.light j) X a)) := by
  obtain ⟨z,_,a,d⟩ := u.next i.airway.right.runway i.airway.right i.airway.incl
  obtain ⟨_,v,h⟩ := k.signal a
  have e := (echoes (i.follow u a d x')).next (h x' y)
  obtain ⟨_,o⟩ := e.echo c X
  have t := k.target.receipt_view v y c
  choose Y b using t.ferries
  have l := o.pay e.pass t b
  refine ⟨_,l.neBot,fun _ => l.fare,fun _ m => ?_⟩
  have q := l.movie e.pass (i.view w u x' c).valid.direction t.toValid m
  simp only [Desk.Hom.script_comp, Desk.Hom.script_id, ← k.dim] at q
  exact q

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
