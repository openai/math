module

public import OAI.NumberTheory.Langlands.LatticeModifications.HatchTower
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.CabinFilm

import OAI.NumberTheory.Langlands.LatticeModifications.AngleProof

/-!
# Refinance

Put the pilot at the earlier paid seal. Lifts, readings with full Euler
polynomial, and rates. Then refinance at a higher paying desk, with
agreement on earlier-price readings.

For a simple itinerary, with at most one change of pose, we also
get a canonical slot for the answer: determined by the endpoints,
fee leg, and choice of paying coin (independence of that choice
follows too, for the reading). Because we really commute on seed
arrows.

In particular, for finite refinements:
compute the reading on an original object at a sufficiently ample
refinement; guaranteed to persist.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open Lab Wall PIT Emission Supply

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {x : Years K T}
  {U : UFrame I} {p : x.Wide} {b : x.Buttons} {j : ℕ → ℕ}
  {R R' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'}
  {F G : Face} {m n : T.Records} {P : Counter S F} {Q : Counter S' G}
  {D : Deposit (m.station U F) (x.wide p m) P}
  {E : Deposit (n.station U G) (x.wide p n) Q}
  {f : Counter.Map P Q} {r : ℝ}

abbrev concourse (D : Deposit (m.station U F) (x.wide p m) P) (w : Plank P.ι) :=
  D.berth.lobby w.cone

namespace Airway

abbrev office (a : D.Airway E f) (w : Plank P.ι) (y : E.berth.Coin) :=
  y.log (A := D.concourse w) f.route a.seed

variable {R'' : Roster} {S'' : Wall.Shape R''} {H : Face} {o : T.Records}
  {U' : Counter S'' H} {Z : Deposit (o.station U H) (x.wide p o) U'}
  {g : Counter.Map Q U'}

theorem comp (k : E.Airway Z g) (a : D.Airway E f) : D.Airway Z (g.comp f) where
  incl := k.incl.comp a.incl
  left := a.left
  right := k.right
  stage := a.stage.trans k.stage

open DG

lemma seed_comp (k : E.Airway Z g) (a : D.Airway E f)
    (simple : (F = G ∧ m = n) ∨ (G = H ∧ n = o)) :
    (k.comp a).seed = a.seed.comp k.seed := by
  unfold seed Years.Painting.slide
  refine Eq.trans ?_ (Graph.Map.box_comp _ _ _ _).symm
  refine congrArg₂ Graph.Map.box ?_ ?_
  · rcases simple with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rw [show a.stage.graph = Graph.Map.id _ from Hedge.Includes.refl_graph_teller _]
      rfl
    · rw [show k.stage.graph = Graph.Map.id _ from Hedge.Includes.refl_graph_teller _]
      rfl
  · exact relief.ext (funext (k.incl.good.yaw_transitive a.incl.good a.right k.right))

theorem pass {σ : Type} (L : Lab σ) (p : Route σ P.ι) (a : D.Airway E f) :
    (P.dir.cabin L p).Pass (Q.dir.cabin L (f.route.comp p)) (.id _) a.hom :=
  have k := a.incl.pass a.left a.right
  ⟨rfl,k.at_zero,(Direction.Pass.refl (P.dir.cabin L p)).safe,k.finance,rfl⟩

end Airway

/-- An itinerary in one hop or more, priced with no change of oracle slot. -/
structure Itinerary (D : Deposit (m.station U F) (x.wide p m) P)
    (E : Deposit (n.station U G) (x.wide p n) Q)
    (b : x.Buttons) (j : ℕ → ℕ) (f : Counter.Map P Q) (r : ℝ) : Prop where
  src : D.Airport b j
  tgt : E.Airport b j
  airway : D.Airway E f
  ride {w} : P.Runway w → ∃ v, Q.Runway v ∧ ∀ (y : E.berth.Coin) (c : Seal.Mode),
    y.Aboard v.cone (A := D.concourse w) c f.route airway.seed r

variable [TowerLaw] [Berth.HangarLaw]

def Airport.coin (l : D.Airport b j) {Y : Mint D.berth.B.reader.heart} (y : Y.Good 1) :
    D.berth.Coin :=
  ⟨Y,y,(l.apron l.fits.healthy.runway).flights.feasible y⟩

abbrev Airport.cash [MintLaw] (l : D.Airport b j) : D.berth.Coin :=
  l.coin (Heart.master _).toGood

theorem LiftOff.itinerary (e : D.LiftOff E f r) (l : D.Airport b j) (t : E.Airport b j) :
    D.Itinerary E b j f r where
  src := l
  tgt := t
  airway := e.airway l t
  ride u := by
    obtain ⟨v,k,h⟩ := e.next l t u (e.airway l t)
    exact ⟨v,k,fun y c => h.enter (l.apron u) (t.apron k) y c⟩

namespace Itinerary

variable {w : Plank P.ι} (i : D.Itinerary E b j f r) (u : P.Runway w) (y : E.berth.Coin)

include i

theorem view (w : Plank P.ι) (u : P.Runway w) (y : E.berth.Coin) (c) :
    (i.airway.office w y).AirlineView c (G.light j) r := by
  obtain ⟨v,k,h⟩ := i.ride u
  exact ⟨(h y c).valid (i.tgt.apron k),
    (h y c).manifest.ready,(i.src.apron u).flights.staffed c,(h y c).manifest.sold⟩

variable [BookLaw] [Price.InitialAPI] [SealLaw]
  {R'' : Roster} {S'' : Wall.Shape R''} {H : Face} {o : T.Records}
  {U' : Counter S'' H} {Z : Deposit (o.station U H) (x.wide p o) U'}
  {g : Counter.Map Q U'}
  {s : ℝ} (t : Z.Airport b j) (e : E.LiftOff Z g s)
  (simple : (F = G ∧ m = n) ∨ (G = H ∧ n = o))

include t e simple

theorem connect [MintLaw] :
    D.Itinerary Z b j (g.comp f) (r*s) where
  src := i.src
  tgt := t
  airway := (e.airway i.tgt t).comp i.airway
  ride u := by
    obtain ⟨v,k,h⟩ := i.ride u
    have a := e.airway i.tgt t
    obtain ⟨v',k',fly⟩ := e.next i.tgt t k a
    refine ⟨v',k',fun z c => ?_⟩
    rw [a.seed_comp i.airway simple, Counter.Map.route_comp _ a.left]
    exact fly.cruise (i.tgt.apron k) (t.apron k') z (h i.tgt.cash c)

include u

variable (z : Z.berth.Coin) (k : E.Airway Z g) (c : Seal.Mode)

lemma persists {a} (l : (Q.dir.cabin w.cone f.route).Eligible a) :
    ((k.comp i.airway).office w z).issue c (k.hom.script a) =
    (i.airway.office w y).issue c a := by
  obtain ⟨v,vk,h⟩ := i.ride u
  obtain ⟨v',k',fly⟩ := e.next i.tgt t vk k
  unfold Airway.office
  rw [k.seed_comp i.airway simple, Counter.Map.route_comp _ k.left]
  exact fly.issue (i.tgt.apron vk) (t.apron k') z (h y c) l

/-- Coherent film at the next stop. -/
theorem continues (X) {a} (l : (Q.dir.cabin w.cone f.route).Eligible a) :
    ((k.comp i.airway).office w z).film c (H.light j) X (k.hom.script a) =
    (i.airway.office w y).film c (G.light j) X a := by
  have dim : H.light j = G.light j := by unfold Face.light; rw [e.rise.slots]
  rw [dim]
  have pass : (Q.dir.cabin w.cone f.route).Pass
      (U'.dir.cabin w.cone (g.comp f).route) (.id _) k.hom := by
    rw [Counter.Map.route_comp _ k.left]
    exact k.pass _ _
  exact Scene.Passbook.film_eq_of_issue pass (i.view w u y c).valid.direction
    (fun _ => i.persists u y t e simple z k c) _ X l

theorem continues_on {f' : Counter.Map P U'} (o : D.Airway Z f') (eqn : f' = g.comp f)
    (X) {a} (l : (Q.dir.cabin w.cone f.route).Eligible a) :
    (o.office w z).film c (H.light j) X (k.hom.script a) =
    (i.airway.office w y).film c (G.light j) X a := by
  subst f'
  exact i.continues u y t e simple z k c X l

omit t e simple

theorem same (z : E.berth.Coin)
    (X) {a} (l : (Q.dir.cabin w.cone f.route).Eligible a) :
    (i.airway.office w z).film c (G.light j) X a =
    (i.airway.office w y).film c (G.light j) X a := by
  have e := i.tgt.liftOff
  have k := e.airway i.tgt i.tgt
  have h := i.continues_on u y i.tgt e (.inr ⟨rfl,rfl⟩) z k c i.airway rfl X l
  rw [show k.hom = .id _ from Counter.Map.deskHom_id k.right, Desk.Hom.script_id] at h
  exact h

end Itinerary

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
