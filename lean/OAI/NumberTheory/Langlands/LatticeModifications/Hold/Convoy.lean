module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Tunnel
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Bloom
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeMeal

/-!
Binary drill convoy: frame, car and gate.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}
open Cache.Freight

variable {c : Rider x U m Y}

structure Rig (c : Rider x U m Y) where
  X : Face
  Z : Face
  side : Bool
  ready : c.Ready
  lot : Estate x U m X Y Z

structure Car (r : Rig c) where
  box : Batch c.M.N
  year : I → Qty
  v : c.V

namespace Car
variable {r : Rig c} (p : Car r)

structure Fit (w u : Qty) (a b : ℝ) : Prop where
  wave : Wave x U m r.X p.box w p.year a
  bloom : c.Bloom u b p.v

abbrev seat := load p.box p.v
abbrev keel := joint r.side p.box p.v.box
abbrev top (q) := joint r.side p.box (c.stack p.v q)
abbrev deck := p.top c.y.box
abbrev years := p.year + (p.v.year + c.y.year)
abbrev hoist (q) : Tape c.M (c.stack p.seat q) (p.top q) :=
  cube r.side p.box c.t.batch p.v q

def gate [Serre.Available.{0}] : Gate c p.deck := ⟨p.seat, mealMap U c.p (p.hoist c.y.box)⟩

namespace Fit
variable {p} {w u : Qty} {a b : ℝ} (h : p.Fit w u a b)
include h

lemma deck_wave : Wave x U m r.Z p.deck (w + u) p.years (a * b) :=
  r.lot.merge _ h.wave (h.bloom.wave r.ready)

lemma here : c.Here p.seat :=
  ⟨r.lot.loaded h.wave h.bloom.grown, h.bloom.here.2⟩

variable {q : Sheet c.M.N Unit} (pq : c.Pack q) (ok : Y.White (p.v.width + q.tag.width))

include pq ok in
lemma top_ok : (plank U c.p).ok (glow c.p (p.top q.box)) :=
  r.lot.total.fits (r.lot.merge _ h.wave (h.bloom.wave_test r.ready pq ok))

include pq ok in
lemma seat_ok : (plank U c.p).ok (glow c.p (c.stack p.seat q.box)) :=
  r.lot.right.fits (r.lot.right.stack_wave r.ready.mast h.here.1 pq ok)

variable [Serre.Available.{0}]

include pq ok in
lemma iso : (mealMap U c.p (p.hoist q.box)).IsIso :=
  cube_iso _ _ r.lot.solo r.lot.graft.slots
    (Wave.stays h.wave) (Wave.stays (h.bloom.wave_test r.ready pq ok))

lemma good : p.gate.Good := by
  have i := h.iso r.ready.tester h.bloom.white
  have e : (c.y.sheet ()).box = c.y.box := rfl
  rw [e] at i
  exact ⟨h.here, i⟩

end Fit
end Car
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
