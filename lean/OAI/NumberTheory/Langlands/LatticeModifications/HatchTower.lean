module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth.Hangar
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Painting

/-!
# Tower

Which aprons are available for actual deposits, and which
legs conduct flights?
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab Wall PIT Emission Supply

namespace Wall.Counter

variable {R R' : Roster} {S : Shape R} {S' : Shape R'}
  {F G : Face} {P : Counter S F} {Q : Counter S' G}

/-- An available board. -/
structure Runway (P : Counter S F) (w : Plank P.ι) : Prop where
  full : w.Full
  live : w.All fun y => P.Live (qr y)

lemma Healthy.runway (h : P.Healthy) : P.Runway P.footing :=
  ⟨P.full_footing,h.live_footing⟩

namespace Runway

variable {w : Plank P.ι} {f : Map P Q}

theorem sup {v : Plank P.ι} (u : P.Runway w) (l : v.All fun y => P.Live (qr y)) :
    P.Runway (w ⊔ v) :=
  ⟨u.full.mono le_sup_left,u.live.sup l⟩

lemma tube (u : P.Runway w) (p : P.Healthy) : w.cone.tube ⊆ P.cone.tube :=
  fun _ a => u.full.pos_le (u.live.mono fun _ y => p.nn.mpr y.1) _ a

/-- You never have to shrink the next available board. -/
theorem next (u : P.Runway w) {v} (k : Q.Runway v) (q : Q.Healthy) (h : f.Incl) :
    ∃ z, v ≤ z ∧ Q.Runway z ∧ f.route.Safe w.cone z.cone := by
  have a : Q.Runway (v ⊔ w.map f.mat) := by
    refine k.sup (u.live.map ?_)
    intro x e
    rw [← h.good.qr_mat q]
    exact h.good.live q h.lit e
  rw [h.good.route_eq q]
  exact ⟨_,le_sup_left,a,u.full.safe_of_map a.full le_sup_right⟩

end Runway

lemma Map.yaw_still (p : P.Healthy) :
    (Map.id P).yaw.toAddMonoidHom = .id _ := by
  refine AddMonoidHom.ext fun a => ?_
  have h : qr ((Map.id P).yaw a) = qr a :=
    p.full.bijective.1 (Map.good_id.cost_yaw p a)
  exact funext fun i => Rat.cast_injective (α := ℝ) (congrFun h i)

end Wall.Counter

namespace Wall.Counter.Map

variable {F G H : Face} {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'}
    {S'' : Wall.Shape R''} {P : Counter S F} {Q : Counter S' G} {T : Counter S'' H}
    {f : Map P Q} {g : Map Q T}

lemma Incl.comp (k : g.Incl) (h : f.Incl) : (g.comp f).Incl :=
  ⟨k.good.comp h.good, h.face.trans k.face, by
    rw [comp_base, k.base, h.base, Face.extendTo_comp _ h.face]⟩

lemma Good.yaw_transitive (k : g.Good) (h : f.Good) (q : Q.Healthy) (t : T.Healthy)
    (a : P.Yaw) : (g.comp f).yaw a = g.yaw (f.yaw a) := by
  have e : qr ((g.comp f).yaw a) = qr (g.yaw (f.yaw a)) := by
    apply t.full.bijective.1
    rw [(k.comp h).cost_yaw t, k.cost_yaw t, h.cost_yaw q]
    rfl
  exact funext fun i => Rat.cast_injective (α := ℝ) (congrFun e i)

end Wall.Counter.Map

namespace Teller.Deposit

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {x : Years K T}
  {U : UFrame I} {p : x.Wide} {b : x.Buttons} {j : ℕ → ℕ}
  {R R' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'}
  {F G : Face} {m n : T.Records} {P : Counter S F} {Q : Counter S' G}
  {D : Deposit (m.station U F) (x.wide p m) P}
  {E : Deposit (n.station U G) (x.wide p n) Q}

section
variable (D E b j)

/-- Direct refinance, including quoted rate. -/
structure LiftOff (g : Counter.Map P Q) (r : ℝ) : Prop where
  angle : Angle D E (.id _) g
  rise : Theme.Records.Augment U F m G n r

/-- At a stop, including trivial incidence. -/
structure Airport (D : Deposit (m.station U F) (x.wide p m) P) (b : x.Buttons) (j : ℕ → ℕ) :
    Prop where
  fits : D.Fits b j
  liftOff : D.LiftOff D (.id _) 1

end

variable [Serre.Available.{0}]

/-- Enough to attach transporting seed data. -/
structure Airway (D : Deposit (m.station U F) (x.wide p m) P)
    (E : Deposit (n.station U G) (x.wide p n) Q)
    (g : Counter.Map P Q) : Prop where
  incl : g.Incl
  left : P.Healthy
  right : Q.Healthy
  stage : (x.stage U).Includes F m G n

variable {g : Counter.Map P Q}

def Airway.seed (a : D.Airway E g) : D.berth.B.seeds.Map E.berth.B.seeds :=
  D.paint.slide E.paint a.stage g.yaw.toAddMonoidHom
    fun _ h => a.incl.good.yaw_mem a.right h

abbrev Airway.hom (a : D.Airway E g) := a.incl.good.deskHom a.right

/-- A direct flight is authorized, with every choice of runways compatible
with the price route. -/
structure Cleared (D : Deposit (m.station U F) (x.wide p m) P)
    (E : Deposit (n.station U G) (x.wide p n) Q)
    (g : Counter.Map P Q) (r : ℝ) (d : ℕ) : Prop where
  airway : D.Airway E g
  apron {w} : P.Runway w → D.berth.Apron w.cone d
  flight {w : Plank P.ι} {K : Lab Q.ι} : P.Runway w → g.route.Safe w.cone K →
    D.berth.Flight E.berth w.cone K airway.hom airway.seed r

class TowerLaw : Prop where
  cleared [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {x : Years K T}
      {U : UFrame I} {p : x.Wide} {b : x.Buttons} {j : ℕ → ℕ}
      {R R' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'}
      {F G : Face} {m n : T.Records} {P : Counter S F} {Q : Counter S' G}
      {D : Deposit (m.station U F) (x.wide p m) P}
      {E : Deposit (n.station U G) (x.wide p n) Q}
    {g : Counter.Map P Q} {r} :
    D.Fits b j → E.Fits b j → D.LiftOff E g r → D.Cleared E g r (F.light j)

variable [TowerLaw] {r : ℝ} {w : Plank P.ι}

theorem LiftOff.cleared (e : D.LiftOff E g r) (l : D.Airport b j) (t : E.Airport b j) :
    D.Cleared E g r (F.light j) :=
  TowerLaw.cleared l.fits t.fits e

theorem Airport.apron (l : D.Airport b j) (u : P.Runway w) :
    D.berth.Apron w.cone (F.light j) :=
  (l.liftOff.cleared l l).apron u

theorem LiftOff.airway (e : D.LiftOff E g r) (l : D.Airport b j) (t : E.Airport b j) :
    D.Airway E g :=
  (e.cleared l t).airway

theorem LiftOff.next (e : D.LiftOff E g r) (l : D.Airport b j) (t : E.Airport b j)
    (u : P.Runway w) (a : D.Airway E g) :
    ∃ z, Q.Runway z ∧ D.berth.Flight E.berth w.cone z.cone a.hom a.seed r := by
  obtain ⟨z,_,v,s⟩ := u.next a.right.runway a.right a.incl
  exact ⟨z,v,(e.cleared l t).flight u s⟩

end Teller.Deposit

end OAI.NumberTheory.Langlands.LatticeModifications
