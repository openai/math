module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Prologue

/-!
# Poster points and their sheets

A horizontal probe will give a "poster" point for every seed and
line argument of positive width. Fix sheet layouts for reading each
of these poster points.

* Unary: the `wx` packing
* Peak: the kiosk parcel, and an alternate layout, "playbill", with
  the `wx` packing at the left.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

structure Poster (x : Pod S B) (w : Kiosk B) where
  s : w.Seed
  q : x.edict.Packet
  flat : q.val.tag.yaw = 0
  one : x.test.rank q = 1
  white : x.F.White (w.wx x s q).tag.width

abbrev Poster.notice (p : Poster x w) := w.wx x p.s p.q

abbrev Poster.width (p : Poster x w) := p.notice.tag.width

lemma Poster.yaw (p : Poster x w) : p.notice.tag.yaw = 0 := by
  change (0 + 0) + p.q.val.tag.yaw = _
  rw [p.flat,add_zero,add_zero]

namespace Ticket

variable (t : Ticket o)

def syllables (i : I) :=
  deg (w.right.text i) + deg (w.satellite.w i) + deg (t.pref i)

def battery (_t : Ticket o) (i : I) : B.N i :=
  (w.right.aux i ⊗ₒ w.satellite.aux i) ⊗ₒ tUnit _

abbrev extra : Batch B.N :=
  fun i => .atom (t.syllables i) (t.battery i)

variable (p : Poster x w)

abbrev program := w.parcel o.p o.z p.s (t.libretto p.q).val

@[instance_reducible]
def playbill : Sheet (v.turret.machine B).N v.Yaw :=
  ⟨v.turret.parcel B (p.notice.box.mul t.extra),(t.program p).tag⟩

lemma width :
    (t.playbill p).tag.width = p.width + o.extraWidth t.a := by
  change (0 + (p.s.grain.width + w.satellite.width)) + (o.load t.a + p.q.val.tag.width) =
    (0 + p.s.grain.width + p.q.val.tag.width) + (w.satellite.width + o.load t.a)
  ac_rfl

lemma pitch : (t.playbill p).tag.yaw = yaw v t.a := by
  change (0 + (o.north.yaw 0 + o.south.yaw 0)) +
    (yaw v t.a + o.north.yaw p.q.val.tag.yaw) = _
  simp [p.flat]

lemma pair : w.LitPair o.p o.P.bids o.z p.s (t.libretto p.q) := by
  change v.head.live (t.playbill p).tag.width (t.playbill p).tag.yaw
  rw [t.width,t.pitch]
  exact o.clear_width p.white t.pos

end Ticket

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
