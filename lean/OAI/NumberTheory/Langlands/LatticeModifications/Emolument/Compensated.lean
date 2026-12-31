module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Relief
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Compensation through a playbill

Prescriptions linking the office to all live entries of the seed roll:
the packet and edge maps are leased through both rooms.
The effective relief in packets has no underlying movement **at all**;
even after enhancement this specific arrow detects support intrinsically
(`Relief`). And so through packet moves we can see, e.g., any
charge reading at every seed, packet and moved packet simultaneously live:
the marked-relief operation is actual extension on both rooms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter PIT
open scoped Topology

set_option autoImplicit false

variable {I D ι : Type} [AddCommGroup D]
  {M : Machine I} (B : Playbill M D ι) (o : Office M D)

/-- Good for charging a roll on all live entries. -/
structure Compensated (n : ℕ) : Prop where
  stock : B.Stocked n
  cast : B.Cast
  exposure {x p} : B.roll.live x p → Exposure B x p
  move {x} {p q : B.edict.Packet} {f} :
    B.edict.program.Go false p.val q.val f →
      B.roll.live x p → B.roll.live x q →
      (o.lease B.edict.st).pass false (plate B x p) (plate B x q) (B.packetMX x p q f)
  edge {x y} (e : B.seeds.edge x y) {p} :
    B.roll.live x p → B.roll.live y p →
      (o.lease B.edict.st).pass false (plate B x p) (plate B y p) (B.edgeMX e p)

variable {B o} {n : ℕ}

theorem compensated [CastLaw] (s : B.Stocked n)
    (pad : 0 ≤ B.edict.st.pad) (l : o.Laws B.edict) :
    Compensated B o n where
  stock := s
  cast := s.cast
  exposure := exposure s pad
  move g h k := s.toSetup.pass_packet l.valid.toAdmits h k g
  edge e := s.cast.pass l.valid.toAdmits e _

abbrev drift (B : Playbill M D ι) (d : D) (p : B.edict.Packet) :=
  B.edict.lean p (-d)

theorem drift_yaw (d : D) (x : B.seeds.Obj) (p : B.edict.Packet) :
    yaw B x (drift B d p) = yaw B x p - d := by
  rw [yaw, plate, B.plate_yaw, yaw, plate, B.plate_yaw, sub_eq_add_neg, add_assoc]
  rfl

variable (v : Compensated B o n)
include v

/-- For the actual relief action, by identity.
See also `Bends.relief` re `push`. -/
theorem Compensated.drift_pass (b : B.edict.Bends) {d} (e : B.edict.head.eff d)
    {x p} (l : B.roll.live x p) (k : B.roll.live x (drift B d p)) :
    (o.lease B.edict.st).pass false (plate B x p) (plate B x (drift B d p)) (MX.id _ _) ∧
    B.roll.map x ((b.push e).s.app p) =
      B.reader.map (plate B x p) (plate B x (drift B d p)) (MX.id _ _) := by
  have g := b.slide (p := p) e
  have h := v.move g l k
  have m := v.cast.map x (q := drift B d p) g l k
  rw [Playbill.packetMX, MX.wl_id] at h m
  exact ⟨h,m⟩

theorem Compensated.in_view (d : D) (x : B.seeds.Obj) :
    B.test.Tail (fun p => B.roll.live x p ∧ B.roll.live x (drift B d p)) := by
  have t := v.stock.toSetup.tail v.stock.basic.heading
  let y : B.seeds.Obj := (x.1, x.2 + -d)
  apply (t x).and
  refine (t y).mono fun p hp => ?_
  change B.edict.head.live (B.plate y p.val).tag.width _ at hp
  change B.edict.head.live (B.plate x (drift B d p).val).tag.width _
  rw [B.plate_width, B.plate_yaw] at hp ⊢
  change B.edict.head.live (_ + (p.val.tag.width + 0)) (x.2 + (p.val.tag.yaw + -d))
  rw [add_zero, add_comm p.val.tag.yaw, ← add_assoc]
  exact hp

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
