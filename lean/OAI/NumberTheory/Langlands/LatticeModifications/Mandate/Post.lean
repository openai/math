module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Prelude
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Appoints
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Frame

/-!
# From plot to pairing economics

This is where all the ramp logic is brought together. The ministry has
vetted the exact booklets and billing portals in the mixed economy, even as
apertures and unary poses vary. Faced with paired appointments we have (a)
chamber and sale Tiler credentials, (b) Hero via chamber civic appointment,
(c) reign across guards in both wings by authorization of the very era
economy. Thus we can issue a posted appointment and certify its values.
Finally, dispatch gives parity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}

open PIT Peak Ministry Lighthouse

variable [Serre.Available.{0}]

namespace Jubilee

variable {I : Type} {M : Machine I} {r : Cab M P} {a : Staff M} {c : Census}
  {j : Jubilee P}
  (e : j.Powder r c) (u : r.Chest j.H)

include e u

section
variable (t : j.Route) (w : j.L.Weak) (h : a.Valid r.U)
include t w h

lemma launch :
    Launched (j.Q r) P.feather j.prices (j.sailX r a) (j.sailY r a) (j.duo r a) where
  barometric := t.barometric
  lanes := t.lanes
  loose := loose t w h
  left := ⟨⟨_,reinsX e u⟩, t.ventures_x⟩
  right := ⟨⟨_,reinsY e u⟩, t.ventures_y⟩

end

variable [Bunker.EstateAPI l.ground] [AppointsKit]
  (t : j.Route) (h : a.Valid r.U) (s : r.Start c)
omit u
include t h s

/-- Appointment receipts at all selected sale schedules.
Here the appointments themselves only draw on `z`: the
left and right jobs in this result are free to vary,
for example to get links from the same receipt to more ramps. -/
lemma appoints {m : j.Menu} (p : j.Sold r j.frame m) :
    (j.Q r).Appoints (v := j.arena r a.z) P.feather.paint j.frame j.prices m
      (2 * S.clock.totalDim) :=
  AppointsKit.appoints e.receives
    { basic := s.awake.basic h.z
      ahead := by change 0 < 5; decide
      panels := s.good.panels
      lanes := t.lanes
      dim := le_rfl
      calibrated := ⟨_,rfl,t.barometric⟩
      frame := Clerk.frame_good j.scope
      budget := Clerk.frame_bounded j.scope
      permit k := (p k).2
      tiler := j.tiler r e.outlook p }

lemma orders {m : j.Menu} (p : j.Sold r j.frame m) :
    j.Orders r a (j.appointment r a.z m) := by
  have d := appoints e t h s p
  have c := s.chest _ e.head
  have x := c.basic false j.X j.L.hx h.x
  have y := c.basic true j.Y j.L.hy h.y
  have rx := reinsX (a := a) e c
  have ry := reinsY (a := a) e c
  exact
    { ground := ⟨d.valid,by change (1:ℚ) < 2; norm_num,t.lanes⟩
      issued := d.issued
      escort_x := d.escort t.ventures_x x.heading rx
      escort_y := d.escort t.ventures_y y.heading ry
      warrant_x := d.warrant t.ventures_x x.heading rx rfl (c.adjusted false)
        (r.calls j.H false j.X a.x j.L.hx) (c.noon false j.X a.x j.L.hx)
      warrant_y := d.warrant t.ventures_y y.heading ry rfl (c.adjusted true)
        (r.calls j.H true j.Y a.y j.L.hy) (c.noon true j.Y a.y j.L.hy) }

variable [DriveLaw] [DispatchKit]
omit t

lemma wage (w : j.L.Weak) : j.Wages r c a := by
  have t := j.route s.good e.outlook w
  have c := s.chest _ e.head
  have q := launch e c t w h
  exact
    { start := s
      valid := h
      powder := e
      route := t
      pilot := pilot (e.sells (Clerk.frame_good _))
        (c.basic false j.X j.L.hx h.x)
        (c.basic true j.Y j.L.hy h.y)
        q.loose (fun p => orders e t h s p)
      launch := q
      radiance := DispatchKit.radiance (j.council r a.z) j.scope
        s.wealth s.ci e.grant.bank.basic e.aura e.parity q }

end Jubilee

variable [Bunker.EstateAPI l.ground] [AppointsKit] [DriveLaw] [DispatchKit]

lemma Cab.Start.prelude {I : Type} {M : Machine I} {r : Cab M P} {c g}
    (s : r.Start c) (k : ∀ q : Plot P, q.Approved c g → q.Powder r c) :
    r.Prelude c g where
  toStart := s
  powder := k
  wages _ p _ v := Jubilee.wage (k _ p.toApproved) v s p.weak

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
