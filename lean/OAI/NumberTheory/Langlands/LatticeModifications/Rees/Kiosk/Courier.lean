module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Broach
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard

/-!
Payload passage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall
open _root_.CategoryTheory DG Shuttle Filter

variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v} {w : Kiosk B}

namespace Kiosk


variable {s t : w.Seed} {z : Stamp B} {a : v.Bids} {P : High v} {R : Crown v}

lemma forward_of_arrow (σ : w.hedge.Arrow s.grain t.grain) : s.Forward t :=
  σ.legal.width

lemma parcel_yaw (q) :
    (w.parcel p z s q).tag.yaw = q.tag.yaw := by
  change (w.context p z s).sheet.tag.yaw + _ = _
  rw [context_yaw, zero_add]

namespace Ready

variable (u : w.Ready p)
include u

lemma snd :
    Tendsto Prod.snd (v.turret.station v.wharf.st).U.f w.hedge.st.U.f := by
  rw [u.yard, ← u.fits.left.uf]
  exact v.turret.snd _

lemma year_le (h : s.Forward t) (q) :
    ∀ᶠ i in (v.turret.station v.wharf.st).U.f,
      (w.parcel p z s q).tag.year i ≤ (w.parcel p z t q).tag.year i := by
  filter_upwards [u.snd.eventually h] with i hi
  change 0 + (s.grain.year i.2 + w.satellite.year i.2) + q.tag.year i ≤ _
  exact add_le_add (add_le_add le_rfl (add_le_add hi le_rfl)) le_rfl

lemma payload_uses (σ : w.hedge.Arrow s.grain t.grain) :
    (w.payload p z σ).Uses (v.turret.station v.wharf.st).U
      (fun i => w.hedge.region i.2) := by
  refine (MX.Uses.wr ?_ _).wl _
  filter_upwards [u.snd.eventually σ.legal.supports] with i hi
  intro j k l
  exact hi

variable (sibling : w.Sibling (v := v) z) (credit : w.Credit (x := x) (y := y) a P R)
  {q d : (v.edict a).Packet}
include sibling credit

lemma payload_pass (hs : w.LitPair p a z s q) (ht : w.LitPair p a z t q)
    (h : s.Forward t) (f) :
    P.pass false (w.parcel p z s q.val) (w.parcel p z t q.val) f := by
  refine credit.passage.growth _ _ _ (u.lit sibling hs) (u.lit sibling ht)
    (u.year_le h _) ?_ (Guard.ok_any _)
  rw [parcel_yaw, parcel_yaw, PIT.Heading.relax, sub_self]
  exact credit.basic.heading.zero

lemma parcel_pass (hs : w.LitPair p a z s q) (ht : w.LitPair p a z s d) {k f}
    (g : (v.edict a).program.Go k q.val d.val f) :
    P.pass k (w.parcel p z s q.val) (w.parcel p z s d.val)
      (f.wl (w.context p z s).sheet.box) :=
  let c := u.joint_global sibling a s
  credit.passage.go _ c.toOK (c.use _ q.ok) (c.use _ d.ok) q.ok d.ok hs ht g

end Ready

variable (p z R)

@[instance_reducible]
def send (q) (σ : w.hedge.Arrow s.grain t.grain) :
    R.obj (w.parcel p z s q) ⟶ R.obj (w.parcel p z t q) :=
  R.map _ _ ((w.payload p z σ).wr _)

@[instance_reducible]
def relay (s : w.Seed) (q d) (f : MX (v.turret.machine B) q.box d.box) :
    R.obj (w.parcel p z s q) ⟶ R.obj (w.parcel p z s d) :=
  R.map _ _ (f.wl (w.context p z s).sheet.box)

variable {p z R}

namespace Ready

variable (u : w.Ready p) (sibling : w.Sibling (v := v) z)
  (credit : w.Credit (x := x) (y := y) a P R)
  {q d : (v.edict a).Packet}
include u sibling credit

theorem cross
    (σ : w.hedge.Arrow s.grain t.grain)
    (hs : w.LitPair p a z s q) (hd : w.LitPair p a z s d)
    {f} (g : (v.edict a).program.Go false q.val d.val f) :
    send p z R q.val σ ≫ relay p z R t q.val d.val f =
      relay p z R s q.val d.val f ≫ send p z R d.val σ := by
  have k := forward_of_arrow σ
  have ht := u.lit_forward k hs
  have hj := u.lit_forward k hd
  have a1 := u.lit sibling hs
  have a2 := u.lit sibling hd
  have b1 := u.lit sibling ht
  have b2 := u.lit sibling hj
  have L := credit.reads.seq a1 b1 b2
    (u.payload_pass sibling credit hs ht k ((w.payload p z σ).wr _))
    (u.parcel_pass sibling credit ht hj g)
  have R := credit.reads.seq a1 a2 b2
    (u.parcel_pass sibling credit hs hd g)
    (u.payload_pass sibling credit hd hj k ((w.payload p z σ).wr _))
  refine L.2.symm.trans ((credit.reads.same a1 b2 L.1 ?_).2.trans R.2)
  exact (u.payload_uses σ).interchange ((v.edict a).loom.uses g)
    ((v.turret.snd _).eventually u.seed_region)

theorem payload_eq
    (hs : w.LitPair p a z s q) (ht : w.LitPair p a z t q)
    (h : s.Forward t) (f g)
    (k : w.Fleck v (a := w.parcel p z s q.val) (d := w.parcel p z t q.val) (f - g)) :
    R.map (w.parcel p z s q.val) (w.parcel p z t q.val) f =
      R.map _ _ g := by
  have e1 := u.lit sibling hs
  have e2 := u.lit sibling ht
  have n := credit.fleck _ _ _ e1 e2 (u.year_le h _)
    (by rw [parcel_yaw, parcel_yaw]) k
  have go := u.payload_pass sibling credit hs ht h
  have a := (credit.reads.add e1 e2 (go (f-g)) (go g)).2
  rwa [sub_add_cancel,n,zero_add] at a

end Ready

end Kiosk
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
