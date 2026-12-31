module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Painting
public import OAI.NumberTheory.Langlands.LatticeModifications.Restricted
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Pigment
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

@[expose] public noncomputable section

/-!
# Yaws through a door
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG PIT Emission Supply

namespace PIT

lemma relief.ext {G : Graph} {D : Type} [AddCommGroup D] {eff : D → Prop}
    {f g : Graph.Map G (relief eff)} (h : f.obj = g.obj) : f = g := by
  rcases f with ⟨f,F⟩
  rcases g with ⟨g,H⟩
  cases h
  congr
  funext i j e
  cases F e; cases H e; rfl

lemma Hedge.Includes.refl_graph_teller {I : Type} {M : Machine I} (p : Hedge M) :
    (Hedge.Includes.refl p).graph = Graph.Map.id p.grove.graph := by
  unfold Hedge.Includes.graph Graph.Map.id
  congr
  funext i j e
  apply Hedge.Arrow.ext
  funext k
  exact (Car.Twin.refl _).clone_eq

end PIT

namespace Emission.Years.Painting

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}
    {D D' ι ι' : Type}
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records}
    (p : x.Painting U F m D ι) (q : x.Painting U G n D' ι')

variable [AddCommGroup D] [AddCommGroup D']

lemma door_slide (z : p.head.eff 0) (t : q.head.eff 0)
    (e : (x.stage U).Includes F m G n)
    (φ : D →+ D') (h : ∀ d, p.head.eff d → q.head.eff (φ d)) :
    (p.door z).comp (p.slide q e φ h) =
      (e.seeds F.plainHead.eff).comp (q.door t) := by
  unfold door slide Hedge.Includes.seeds
  erw [Graph.Map.box_comp, Graph.Map.box_comp]
  congr 1
  apply relief.ext
  exact funext fun _ => map_zero φ

lemma door_slide_same {q : x.Painting U F m D' ι'}
    (z : p.head.eff 0) (t : q.head.eff 0)
    (e : (x.stage U).Includes F m F m)
    (φ : D →+ D') (h : ∀ d, p.head.eff d → q.head.eff (φ d)) :
    (p.door z).comp (p.slide q e φ h) = q.door t := by
  rw [p.door_slide q z t]
  erw [Hedge.Includes.seeds,Hedge.Includes.refl_graph_teller,Graph.Map.box_id]
  rfl

lemma outline_slide (z : p.head.eff 0) (e : (x.stage U).Includes F m F m) :
    (x.outline U F m).slide p e 0 (fun _ _ => z) = p.door z := by
  erw [slide,Hedge.Includes.refl_graph_teller]
  rfl

end Emission.Years.Painting
end OAI.NumberTheory.Langlands.LatticeModifications

/-!
# The common tester at the corner of an angle
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Supply Emission Wall

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {S'' : Wall.Shape R''}
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} {p : x.Wide}
    {C : Counter S'' F} {P : Counter S F} {Q : Counter S' G}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit (n.station U G) (x.wide p n) Q}
    {b : x.Buttons} {j : ℕ → ℕ}

def Deposit.corner (D : Deposit (m.station U F) (x.wide p m) P) (f : Counter.Map C P) :=
  (D.shell (x.wharf m U F)).restrict f

namespace Angle

variable {f : Counter.Map C P} {g : Counter.Map C Q}
    (h : Angle D E f g)

include h

lemma dim (d : D.Fits b j) (e : E.Fits b j) :
    D.orchard.dim = E.orchard.dim := by
  rw [d.dim,e.dim,Face.light,Face.light,h.growth.choose_spec.slots]

lemma honest [Deposit.BillingLaw] (d : D.Fits b j) :
    (D.corner f).Honest :=
  d.window.honest.restrict h.left h.center

lemma similar {w a} (l : C.ledger.live w a) (k) :
    ((D.corner f).office.duo.cut a k).Alike
      (M := x.machine m) (R := (x.machine n).R)
      (E.office.duo.cut (g.yaw a) k) (m.station U F) w :=
  (h.sync w a l).plate k

lemma axis (d : D.Fits b j) (e : E.Fits b j) {w a}
    (l : C.ledger.live w a) :
    ∃ (r : Reel (x.machine m) P.Yaw) (r' : Reel (x.machine n) Q.Yaw),
      let p := r.forge D.orchard.dim w (f.yaw a)
      let q := r'.forge D.orchard.dim w (g.yaw a)
      r.Reflects (M := x.machine m) (R := (x.machine n).R) r'
        (m.station U F) w (f.yaw a) (g.yaw a) ∧
      p.Stocks (m.station U F) (.any _) ∧
      p.Backs (rate w a) (D.corner f).edict ∧
      p.Backs (rate w (f.yaw a)) D.layer ∧
      q.Backs (rate w (g.yaw a)) E.layer := by
  obtain ⟨r,r',reflect,reliable,reliable',k⟩ := (h.sync w a l).program
  have cr : (x.wharf m U F).st.U.CI := d.ci
  have cs : (m.station U F).U.CI := d.ci
  refine ⟨r,r',reflect,k.stocks _,?_⟩
  let p := r.forge D.orchard.dim w (f.yaw a)
  have win : D.teller.Funds (x.wharf m U F) D.orchard.dim w (f.yaw a) p :=
    reliable.funds d.toPosted.ledger (h.left.live d.healthy l) rfl (k.stocks _)
  refine ⟨?_,win.backs (w := x.wharf m U F) P D.office,?_⟩
  · exact (win.reprice (φ := f.yaw.toAddMonoidHom)).backs (w := x.wharf m U F) C (D.corner f).office
  · rw [h.dim d e]
    have cr' : (x.wharf n U G).st.U.CI := e.ci
    exact reliable'.backs (w := x.wharf n U G) (t := E.teller) e.toPosted.ledger (h.right.live e.healthy l) rfl _

end Angle
end OAI.NumberTheory.Langlands.LatticeModifications.Teller

/-!
# Paying along both legs of an angle
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Supply Emission Wall Lab

variable [Serre.Available.{0}]

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {S'' : Wall.Shape R''}
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} {p : x.Wide}
    {C : Counter S'' F} {P : Counter S F} {Q : Counter S' G}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit (n.station U G) (x.wide p n) Q}
    {b : x.Buttons} {j : ℕ → ℕ}

namespace Shell

variable (H : Shell (x.wharf m U F) C)

@[instance_reducible] def paint : x.Painting U F m C.Yaw C.ι where
  head := C.ledger.heading
  orders := H.edict.toOrders
  reader := H.office.reader U

@[instance_reducible] def berth : Berth (x.machine m) C.Yaw C :=
  ⟨H.paint.bill, C.bill⟩

def door := H.paint.door C.costs.E.zero_mem

variable (E)
variable {g : Counter.Map C Q} (l : g.Incl) (q : Q.Healthy)

def slide (i : (x.stage U).Includes F m G n) :=
  H.paint.slide E.paint i g.yaw.toAddMonoidHom (fun _ h => l.good.yaw_mem q h)

def Linked : Prop :=
  ∀ i, ∃ r, Nonempty (TillLink H.paint.bill E.paint.bill
    (H.slide E l q i) C.footing.cone (l.good.deskHom q).route r)

lemma gangway (i : (x.stage U).Includes F m G n) :
    H.berth.Gangway E.berth (l.good.deskHom q) (H.slide E l q i) := by
  refine ⟨_,_,rfl,fun d y => ?_⟩
  change g.yaw (y - C.bill d) = g.yaw y - Q.bill ((l.good.depth q) d)
  rw [map_sub]
  exact congrArg (_ - ·) (l.good.yaw_val q d)

variable {E H l q} [BerthLaw]

lemma Linked.voyage (k : H.Linked E l q) {a b} (u : H.berth.On a) (v : E.berth.On b)
    (i : (x.stage U).Includes F m G n)
    {t : (x.scene U F m).seed.Map (x.scene U G n).seed}
    (s : H.door.comp (H.slide E l q i) = t.comp E.door) :
    H.berth.Voyage E.berth H.door E.door t (l.good.deskHom q) := by
  obtain ⟨_,⟨z⟩⟩ := k i
  exact ⟨_, H.gangway E l q i, .of_link u v (l.pass u.bond.healthy q).finance z, s⟩

end Shell

namespace Angle

variable {f : Counter.Map C P} {g : Counter.Map C Q}

structure Links (l : D.Fits b j) (r : E.Fits b j) (a : Angle D E f g) : Prop where
  berth : (D.corner f).berth.On (F.light j)
  left : (D.corner f).Linked D a.left l.healthy
  right : (D.corner f).Linked E a.right r.healthy

end Angle

class AngleLinkLaw : Prop where
  links [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {S'' : Wall.Shape R''}
      {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} {p : x.Wide}
      {C : Counter S'' F} {P : Counter S F} {Q : Counter S' G}
      {D : Deposit (m.station U F) (x.wide p m) P}
      {E : Deposit (n.station U G) (x.wide p n) Q}
      {b : x.Buttons} {j : ℕ → ℕ}
      {f : Counter.Map C P} {g : Counter.Map C Q}
      (l : D.Fits b j) (r : E.Fits b j) (a : Angle D E f g) :
    Angle.Links l r a

variable [DayLaw] [DepositLaw] [BerthLaw]

lemma Deposit.Fits.issue (l : D.Fits b j) :
    D.Sends (F.light j) := by
  have u := l.served.on_
  have z := u.serving.sold l.served.link.some l.age.choose_spec.polished
    l.healthy.valid.safe
  exact {
    feasible := u.feasible
    valid c := u.valid l.served.paid (z c _).sold
    sold c := by
      erw [passbook, Berth.passbook_eq _ _ _ u.feasible]
      exact z c _
  }

variable [Price.InitialAPI] [BookLaw] [SealLaw]

namespace Angle

variable {f : Counter.Map C P} {g : Counter.Map C Q}
    {l : D.Fits b j} {r : E.Fits b j} {a : Angle D E f g}

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

theorem Links.compares (k : Links l r a) :
    Compares D E (a.left.good.deskHom l.healthy) (a.right.good.deskHom r.healthy) := by
  intro c d s v
  let H := D.corner f
  have u := l.served.on_
  have w := r.served.on_
  have sale := l.age.choose_spec.sale d r.age.choose_spec a.growth.choose_spec
  obtain ⟨_,open_⟩ := k.berth.serving.opens (A := x.scene U F m) H.door
  rw [(x.stage U).cast_eq d sale.includes]
  have right := k.right.voyage k.berth w sale.includes
    (t := sale.includes.seeds F.plainHead.eff) (H.paint.door_slide E.paint ..)
  apply (right.iff_pays open_ w (a.right.pass a.center r.healthy)
    sale.source.ready sale.target.staffed (r.issue.valid d) v).mpr
  have i : (x.stage U).Includes F m F m := Hedge.Includes.refl _
  have left := k.left.voyage k.berth u i (t := .id _) (H.paint.door_slide_same ..)
  have t := a.left.pass a.center l.healthy
  rw [Face.route_self] at t
  exact left.pays open_ u t sale.source.ready (l.issue.valid c) v

end Angle

omit [Serre.Available] in
theorem angleLaw [AngleLinkLaw] : AngleLaw where
  single l := l.issue
  compares l r _ _ a := (AngleLinkLaw.links l r a).compares

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
