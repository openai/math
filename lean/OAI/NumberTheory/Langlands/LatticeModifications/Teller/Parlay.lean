module

public import OAI.NumberTheory.Langlands.LatticeModifications.Earlier
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slider

/-!
# Parlay: retaining probes for earlier prices across paid comparisons

This gives the interface for adding retained
positive probes to the prices along *both* legs of an Angle. This is over the
full cone, not just the footing. Scaling and measures are handled elsewhere —
here we are dealing with prices, and the literal probe pencils in the testers
(to which we may thus give the role of earlier probes in mass estimates).

The probe shape can have any finite list of directions, live at the corner.
Packets are propagated across from the earlier paid tester to the later one.
In particular, even at comparison by f=id, this does *not* say one can extend
*all* positive tests of the earlier tester. Rather it lets us encounter the
earlier-price collapse situation (“Positive tests for the earlier directions
pull back”) on demand in the arithmetic regime.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open Lab Wall PIT Emission Supply Probe

variable [Serre.Available.{0}]

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {S'' : Wall.Shape R''}
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} {p : x.Wide}
    {C : Counter S'' F} {P : Counter S F} {Q : Counter S' G}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit (n.station U G) (x.wide p n) Q}
    {b : x.Buttons} {j : ℕ → ℕ}
    {f : Counter.Map C P} {g : Counter.Map C Q} {σ : Type} [Fintype σ]

/-- A probe pair for f and g over corner stencil s in earlier prices. -/
structure Parlay (D : Deposit (m.station U F) (x.wide p m) P)
    (E : Deposit (n.station U G) (x.wide p n) Q)
    (f : Counter.Map C P) (g : Counter.Map C Q) (s : Stencil σ C.ι) where
  d : σ → ℕ
  left : Ruler (x.machine m) P.Yaw (Line ℚ d)
  right : Ruler (x.machine n) Q.Yaw (Line ℚ d)
  src : Stencil σ P.ι
  tgt : Stencil σ Q.ι
  src_route (w) : src.route w = f.route (s.route w)
  tgt_route (w) : tgt.route w = g.route (s.route w)
  calibrated_left : left.Calibrated D.paint.bill.edict src
  calibrated_right : right.Calibrated E.paint.bill.edict tgt
  twin : Emission.Reel.Twin (M := x.machine m) (R := (x.machine n).R) U left.reel right.reel
  tags (a) : ∃ t,
    left.tag a = Entry.relabel f.yaw.toAddMonoidHom t ∧
    right.tag a = Entry.relabel g.yaw.toAddMonoidHom t

class ParlayLaw : Prop where
  pair [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {S'' : Wall.Shape R''}
      {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} {p : x.Wide}
      {C : Counter S'' F} {P : Counter S F} {Q : Counter S' G}
      {D : Deposit (m.station U F) (x.wide p m) P}
      {E : Deposit (n.station U G) (x.wide p n) Q}
      {b : x.Buttons} {j : ℕ → ℕ}
      {f : Counter.Map C P} {g : Counter.Map C Q} {σ : Type} [Fintype σ]
      (_ : D.Fits b j) (_ : E.Fits b j) (_ : Angle D E f g)
      (v : σ → C.ι → ℚ) (_ : ∀ i, C.Live (qr (v i))) :
    Nonempty (Parlay D E f g ⟨0,v⟩)

namespace Parlay

variable {s : Stencil σ C.ι} (h : Parlay D E f g s)

def earlier : D.berth.B.test.Pencil h.d h.src := h.calibrated_left.pencil
def later : E.berth.B.test.Pencil h.d h.tgt := h.calibrated_right.pencil

omit [Serre.Available] in
theorem soft (c : C.Healthy) (l : ∀ i, C.Live (qr (s.dir i)))
    {w} (hw : w ∈ (orthant σ).tube) : s.Soft C.cone w :=
  have p := (Stencil.safe_iff (s := s)).mpr fun i => c.nn.mpr (l i).1
  ⟨hw, Filter.mem_of_superset ((orthant σ).open_tube.mem_nhds hw) fun _ t =>
    p.maps_closed ((orthant σ).tube_subset_ctube t)⟩

variable [DepositLaw] [CanvasLaw] [Test.RFLaw]

theorem price_earlier (a : Angle D E f g) (l : D.Fits b j) {w} (hw : s.Soft C.cone w)
    (M : Metal) {k} :
    Light.Pays (Counter.Covenant.cash P D.berth.B.test D.berth.relief M.price k).home
      (h.earlier.light M) (f.route (s.route w)) w 1 := by
  rw [← h.src_route w]
  exact l.served.on_.till_softly _ M
    (hw.map (a.left.good.safe l.healthy a.center) h.src_route)

theorem price_later (a : Angle D E f g) (r : E.Fits b j) {w} (hw : s.Soft C.cone w)
    (M : Metal) {k} :
    Light.Pays (Counter.Covenant.cash Q E.berth.B.test E.berth.relief M.price k).home
      (h.later.light M) (g.route (s.route w)) w 1 := by
  rw [← h.tgt_route w]
  exact r.served.on_.till_softly _ M
    (hw.map (a.right.good.safe r.healthy a.center) h.tgt_route)

end Parlay

variable [ParlayLaw]

namespace Parlay

/-- Particularly simple earlier probe selection: any positive horizontal widths. -/
theorem horizontal [Fintype F] (l : D.Fits b j) (r : E.Fits b j) (a : Angle D E f g) :
    ∃ s : Stencil F C.ι, Nonempty (Parlay D E f g s) ∧ (∀ w, s.route w = C.dir.old w) ∧
      ∀ w ∈ (orthant F).tube, s.Soft C.cone w := by
  let s : Stencil F C.ι := ⟨0,fun i => C.hor (Euler.axis i)⟩
  have live (i) : C.Live (qr (s.dir i)) :=
    a.center.live_footing _ (Plank.mem_sup.mpr (.inr (Plank.map_mem _ (Plank.axis_mem _))))
  refine ⟨s, ParlayLaw.pair l r a _ live, fun w => ?_, fun _ => soft a.center live⟩
  have e : s.mat = C.hor := Euler.linearMap_ext fun i => s.mat_axis i
  change _ = Route.ofRat C.hor w
  rw [Stencil.route_apply, Route.ofRat_apply, e, show s.origin = 0 from rfl]
  simp

/-- If corner lab is presented by a full positive plank (or on its prices
already in such a plank). -/
theorem in_plank (l : D.Fits b j) (r : E.Fits b j) (a : Angle D E f g)
    {p : Plank C.ι} [Fintype p.Ray] (full : p.Full) (pos : p.All (fun x => C.cone.Pos (qr x))) :
    Nonempty (Parlay D E f g p.stencil) ∧
    (∀ w ∈ (orthant p.Ray).tube, p.stencil.Soft C.cone w) ∧
    ∀ z ∈ p.cone.tube, ∀ t : ℝ, 0 < t →
      ∃ w, p.stencil.Soft C.cone w ∧ p.stencil.route w = t • z := by
  have live (i) : C.Live (qr (p.stencil.dir i)) :=
    a.center.gold_live (a.center.pos.mp (pos i i.property))
  refine ⟨ParlayLaw.pair l r a _ live, (fun _ => soft a.center live), ?_⟩
  intro z hz t ht
  have : t • z ∈ p.cone.tube := by
    change p.cone.Pos (im _)
    rw [map_smul]
    exact p.cone.smul ht hz
  obtain ⟨w,hw,h⟩ := full.stencil.covers this
  exact ⟨w,soft a.center live hw,h⟩

end Parlay
end OAI.NumberTheory.Langlands.LatticeModifications.Teller
