module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Moonlight
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-!
# Eclipse

Two vacuum test plates. They form a track segment in the sense
of Windings (horizontally changing the seed, keeping the tester).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT
open Supply
variable {I D ι : Type} {M : Machine I}

namespace Libration
variable {s : Station I} {m : I → Marker} {c : ℝ}

theorem moment {a : Sheet M.N D} (pad : 0 ≤ s.pad)
    (h : Marked s m a) (k : HasMass s m a.box c) :
    Moment s a.box a.tag.width a.tag.year m c where
  near := h.toClear.near pad
  allowed := h.allowed
  spare := h.regular.spare
  mass := k
  deck := by
    filter_upwards [h.badge, h.term] with i d t
    exact ⟨fun j => ⟨(t j).1, d.1 j, (t j).2⟩, d.2.1.1, d.2.2⟩

structure Phase (s : Station I) (m : I → Marker) (a b : Sheet M.N D) : Prop where
  left : Marked s m a
  right : Marked s m b
  mass : ∃ c, HasMass s m a.box c ∧ HasMass s m b.box c
  white : s.F.White a.tag.width
  width : b.tag.width = a.tag.width
  le : ∀ᶠ i in s.U.f, a.tag.year i ≤ b.tag.year i

namespace Phase
variable {a b : Sheet M.N D} (q : Phase s m a b)
include q

theorem abuts : Abuts s.U a.tag.year b.tag.year := by
  simpa [Abuts, q.width] using q.right.approaches.tendsto.sub q.left.approaches.tendsto

theorem moments (pad : 0 ≤ s.pad) : ∃ c,
    Moment s a.box a.tag.width a.tag.year m c ∧ Moment s b.box a.tag.width b.tag.year m c := by
  obtain ⟨c, l, r⟩ := q.mass
  refine ⟨_, moment pad q.left l, ?_⟩
  rw [← q.width]; exact moment pad q.right r

theorem glides [TowKit] {f : Tape M a.box b.box} {p : Lamps M}
    (hp : Aboard s p) (g : f.Glides s.U) :
    f.Neutral s p ∧ ∀ P : Plate p, Squeeze s a.tag.width a.tag.width P P → f.Fills s P P := by
  obtain ⟨_, l, r⟩ := q.moments hp.pad
  exact TowKit.glide _ _ hp l r q.white q.abuts q.le g

end Phase
end Libration

namespace Playbill

variable [AddCommGroup D] {B : Playbill M D ι} {a b : B.grove.V}
 (s : B.Setup) (valid : B.edict.head.Valid B.edict.st.F)
 (f : B.grove.edge a b)
 (w : (B.grove.grain a).width = (B.grove.grain b).width)
 (r : rank M B.edict.st.U (B.grove.grain a).box = rank M B.edict.st.U (B.grove.grain b).box)
 (d : D) (p : B.edict.Packet)

include s valid f w r in
theorem horizontal_phase (ha : B.roll.live (a, d) p) :
    Libration.Phase B.edict.st B.stamp.mark (B.plate (a, d) p.val) (B.plate (b, d) p.val) := by
  have q : B.edict.loom.OK _ := p.ok
  refine ⟨(s.context _).marked_mul q.toParcel (s.use _ p), (s.context _).marked_mul q.toParcel (s.use _ p),
    ?_, (valid.bright ha).1, ?_, ?_⟩
  · refine ⟨_, (s.context _).hasMass.mul q.toParcel, ?_⟩
    change HasMass _ _ _ (rank _ _ (B.grove.grain a).box * _)
    rw [r]
    exact (s.context _).hasMass.mul q.toParcel
  · rw [B.plate_width, B.plate_width]
    exact congrArg (·+_) w.symm
  · have le := s.station ▸ f.legal.width
    exact le.mono fun _ h => add_le_add_left (add_le_add_right h _) _

include s in
theorem edge_glides [PierKit] (k : ∀ i, M.Mask i)
    (g : Tape.Glides (M := M) (a := (B.grove.grain a).box) (b := (B.grove.grain b).box)
      (fun i _ _ => f.shoot.val i) B.edict.st.U) :
    ((B.edgeMX (.horizontal f d) p).tape k).Glides B.edict.st.U := by
  have fr (x : B.seeds.Obj) : Fresh B.edict.st.U (B.grove.sheet x).box B.stamp.batch := by
    rw [Fresh, Stamp.use]
    exact (s.context x).before.disjoint
  have out (x : B.seeds.Obj) := (s.context x).fresh (s.use x p)
  have tm : Marked B.edict.st B.stamp.mark (B.stamp.sheet D) := s.stamp.1.marked
  have q : B.edict.loom.OK _ := p.ok
  filter_upwards [fr (a, d), fr (b, d), out (a, d), out (b, d), tm.clean, q.clean, g]
    with i f1 f2 o1 o2 c c' g
  exact PierKit.wr _ (PierKit.wl _ g c (Finset.disjoint_union_right.mpr ⟨f1.symm, f2.symm⟩))
    c' (Finset.disjoint_union_right.mpr ⟨o1.symm, o2.symm⟩)

include s valid in
theorem Moonlight.rising [TowKit] {v : Viewer M}
    (h : B.Moonlight v) (hp : Aboard B.edict.st v.lamp) :
    B.Rising where
  unit f w r g d p ha hb := by
    let := pierKit
    have q := horizontal_phase s valid f w r d p ha
    have k := edge_glides s f d p v.mask g
    have j := q.glides hp k
    exact h.unit f d p ha hb j.1 j.2
end Playbill

end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
