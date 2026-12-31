module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Weak
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Drive

/-!
# Pilot

This is the peak-drive receipt at a jubilee,
on the designated envelope and booth at precisely the geometry
of the pair, for any designated staff (so role placements are
unchanged).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}

open PIT Peak

lemma Pairing.Route.weak {q : Pairing P} (t : q.Route) (hw : q.L.Weak) :
    q.saddle.Weak q.L.hx q.L.hy q.L.C :=
  ⟨t.ventures_x.ramp,t.ventures_y.ramp,
    hw.nn_x,
    hw.nn_y,
    hw.pos,fun _ h => Finset.mem_union.mp h,le_rfl⟩

variable {I : Type} {M : Machine I}

namespace Jubilee

section
variable {j : Jubilee P} {r : Cab M P} {a : Staff M}

lemma loose (t : j.Route) (hw : j.L.Weak) (h : a.Valid r.U) : (j.duo r a).Loose :=
  ⟨t.weak hw,h.wharf_x,h.wharf_y⟩

end

variable (j : Jubilee P) (r : Cab M P) (a : Staff M)

/-- Appointment claims before Engine. -/
structure Orders (d : Arena.Appointment (j.envelope r a.z)) : Prop where
  ground : d.Ground (2 * S.clock.totalDim)
  issued : d.Issued
  warrant_x : d.Warrant (j.duo r a).left
  warrant_y : d.Warrant (j.duo r a).right
  escort_x (k) : Arena.Escort (d.month k) (j.duo r a).left (j.portCaller r a)
  escort_y (k) : Arena.Escort (d.month k) (j.duo r a).right (j.starboardCaller r a)

structure Pilot : Prop where
  loose : (j.duo r a).Loose
  sales : ∃ u, j.Sold r j.frame u
  orders {u} : j.Sold r j.frame u → j.Orders r a (j.appointment r a.z u)
  engine {u} : j.Sold r j.frame u → (j.appointment r a.z u).Engine (2 * S.clock.totalDim)
  linked_x : (j.arena r a.z).Linked (j.duo r a).left (j.envelope r a.z).bids
  linked_y : (j.arena r a.z).Linked (j.duo r a).right (j.envelope r a.z).bids
  platform_x : Arena.Platform (j.envelope r a.z) (j.duo r a).left (j.portCaller r a)
  platform_y : Arena.Platform (j.envelope r a.z) (j.duo r a).right (j.starboardCaller r a)

variable {j r a}

lemma pilot [DriveLaw] (sales : ∃ u, j.Sold r j.frame u)
    (vx : (j.port r a).edict.Basic) (vy : (j.starboard r a).edict.Basic)
    (h : (j.duo r a).Loose)
    (orders : ∀ {u}, j.Sold r j.frame u → j.Orders r a (j.appointment r a.z u)) :
    j.Pilot r a := by
  have left {u} (hu : j.Sold r j.frame u) :=
    let o := orders hu
    DriveLaw.drive o.ground o.issued h.saddle.left h.left vx.heading o.warrant_x
  obtain ⟨u,hu⟩ := sales
  have o := orders hu
  exact
    { loose := h, sales := ⟨u,hu⟩
      orders := orders
      engine := fun hw => (left hw).1
      linked_x := (left hu).2
      linked_y := (DriveLaw.drive o.ground o.issued h.saddle.right h.right vy.heading o.warrant_y).2
      platform_x := DriveLaw.platform o.ground h.saddle.left h.left o.escort_x
      platform_y := DriveLaw.platform o.ground h.saddle.right h.right o.escort_y }

end Jubilee
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
