module

public import OAI.NumberTheory.Langlands.LatticeModifications.HatchTower

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Parlay

/-!
# Wages on earlier live tests

In paying at earlier prices one needn't restrict the reading of a
retained probe to seed totals that are *interior* to the later
cone. Live totals from the corner still work. Thus even there
one can use arithmetic authentication through wage leases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open Lab Wall PIT Emission Supply Probe

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {S'' : Wall.Shape R''}
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} {p : x.Wide}
    {C : Counter S'' F} {P : Counter S F} {Q : Counter S' G}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit (n.station U G) (x.wide p n) Q}
    {b : x.Buttons} {j : ℕ → ℕ}
    {f : Counter.Map C P} {g : Counter.Map C Q} {σ : Type} [Fintype σ]
    {s : Stencil σ C.ι}

private lemma maps_label {t : Stencil σ Q.ι}
    (e : ∀ w, t.route w = g.route (s.route w))
    (i : g.Incl) (h : Q.Healthy) (v) :
    t.label v = g.mat (s.label v) := by
  specialize e (-rc (qr v))
  rw [i.good.route_eq h] at e
  have eq : qr (t.label v) = qr (g.mat (s.label v)) := by simpa using congrArg re e
  exact funext fun i => (Rat.cast_injective (α := ℝ)) (congrFun eq i)

variable [Serre.Available.{0}]

lemma Deposit.roll_live (i : E.berth.B.seeds.Obj) (p : E.berth.B.edict.Packet)
    (h : Q.Live (qr (E.berth.B.label i + E.berth.B.test.label p))) :
    E.berth.B.roll.live i p := by
  have q : E.berth.B.edict.loom.OK _ := p.ok
  change Q.ledger.live (E.berth.B.plate i p.val).tag.width (E.berth.B.plate i p.val).tag.yaw
  rw [Playbill.plate_width, Playbill.plate_yaw, Counter.live_iff, Ledger.label_add]
  exact ⟨i.1.2.width.supports.add q.approaches.supports,h⟩

namespace Parlay
variable (Pact : Parlay D E f g s)
  (l : D.Fits b j) (r : E.Fits b j) (a : Angle D E f g)
  {v : σ → ℚ} {z : C.ι → ℚ}

include l a in
lemma label_earlier (v) :
    D.berth.B.test.label (Pact.earlier.f.obj (bundle _ v)) = f.mat (s.label v) := by
  rw [Pact.earlier.label, maps_label Pact.src_route a.left l.healthy]

include r a in
lemma label_later (v) :
    E.berth.B.test.label (Pact.later.f.obj (bundle _ v)) = g.mat (s.label v) := by
  rw [Pact.later.label, maps_label Pact.tgt_route a.right r.healthy]

include l a in
lemma live_earlier (i : D.berth.B.seeds.Obj) (hi : D.berth.B.label i = f.mat z)
    (ok : C.Live (qr (z + s.label v))) :
    D.berth.B.roll.live i (Pact.earlier.f.obj (bundle _ v)) := by
  apply Deposit.roll_live
  rw [hi, Pact.label_earlier l a, ← map_add,
    ← a.left.good.qr_mat l.healthy]
  exact a.left.good.live l.healthy a.left.lit ok

include r a in
lemma live_later (i : E.berth.B.seeds.Obj) (hi : E.berth.B.label i = g.mat z)
    (ok : C.Live (qr (z + s.label v))) :
    E.berth.B.roll.live i (Pact.later.f.obj (bundle _ v)) := by
  apply Deposit.roll_live
  rw [hi, Pact.label_later r a, ← map_add,
    ← a.right.good.qr_mat r.healthy]
  exact a.right.good.live r.healthy a.right.lit ok

/-! ## On presentation

If the stencil is soft on the tube,
each probe in this pair routes its own whole orthant tube into
the tester's *closed* tube. If it presents even one interior
price, it routes its whole tube into the interior. -/

include l a in
lemma safe_earlier (soft : ∀ w ∈ (orthant σ).tube, s.Soft C.cone w) :
    Pact.src.route.Safe (orthant σ) D.berth.B.test.cone := by
  change Pact.src.route.Safe _ P.cone
  exact .of_maps fun _ hw =>
    ((soft _ hw).map (a.left.good.safe l.healthy a.center) Pact.src_route).closed

include r a in
lemma safe_later (soft : ∀ w ∈ (orthant σ).tube, s.Soft C.cone w) :
    Pact.tgt.route.Safe (orthant σ) E.berth.B.test.cone := by
  change Pact.tgt.route.Safe _ Q.cone
  exact .of_maps fun _ hw =>
    ((soft _ hw).map (a.right.good.safe r.healthy a.center) Pact.tgt_route).closed

end Parlay

variable {k : Counter.Map P Q} (Pact : Parlay D E f g s)

theorem Angle.airway [Deposit.TowerLaw] (a : Angle D E (.id _) k)
    (l : D.Fits b j) (r : E.Fits b j) : D.Airway E k := by
  obtain ⟨r',u⟩ := a.growth
  exact (Deposit.TowerLaw.cleared (g := k) (r := r') l r ⟨a,u⟩).airway

/-- Transfer of the total tag for the two probes, even on all seeds
of the earlier probe, when there's a factoring leg from the earlier
rig to the later. -/
theorem Parlay.transfer (a : D.Airway E k) (hA : Angle D E f g) (e : k.comp f = g)
    (i : D.berth.B.seeds.Obj) (v : Line ℚ Pact.d) :
    (E.berth.B.plate (a.seed.obj i) (Pact.later.f.obj v).val).tag =
      Entry.relabel k.yaw.toAddMonoidHom
        (D.berth.B.plate i (Pact.earlier.f.obj v).val).tag := by
  obtain ⟨t,u,v'⟩ := Pact.tags v
  have w : Pact.right.tag v = Entry.relabel k.yaw.toAddMonoidHom (Pact.left.tag v) := by
    rw [u,v']
    change Entry.mk _ _ (g.yaw t.yaw) = _
    rw [← e, a.incl.good.yaw_transitive hA.left.good a.left a.right]
    rfl
  change 0 + (E.berth.B.grove.sheet _).tag + Pact.right.tag v =
    Entry.relabel _ (0 + (D.berth.B.grove.sheet _).tag + Pact.left.tag v)
  rw [zero_add, zero_add, map_add, w]
  rfl

theorem Parlay.transfer_live (a : D.Airway E k) (hA : Angle D E f g) (e : k.comp f = g)
    (i : D.berth.B.seeds.Obj) (v : Line ℚ Pact.d)
    (h : D.berth.B.roll.live i (Pact.earlier.f.obj v)) :
    E.berth.B.roll.live (a.seed.obj i) (Pact.later.f.obj v) := by
  change Q.ledger.live (E.berth.B.plate _ _).tag.width (E.berth.B.plate _ _).tag.yaw
  rw [Pact.transfer a hA e]
  exact a.incl.live a.right h

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
