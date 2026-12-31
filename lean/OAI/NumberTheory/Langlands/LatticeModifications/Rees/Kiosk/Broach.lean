module
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Prow
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Daylight
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Voyage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production

/-!
Joint context is global
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall
open _root_.CategoryTheory DG Shuttle Filter

variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v} {w : Kiosk B}

namespace Kiosk

namespace Ready

variable (u : w.Ready p)

include u

lemma across {a b : Batch B.N}
    (h : Allowed x.wharf.st.U x.wharf.st.K x.F a.use)
    (g : Allowed y.wharf.st.U y.wharf.st.K y.F b.use) :
    Fresh v.wharf.st.U a b := by
  rw [← u.fits.left.uf] at h
  rw [← u.fits.right.uf] at g
  filter_upwards [h.fits, g.fits] with i hi gi
  exact Finset.disjoint_left.mpr fun _ ha hb =>
    Finset.disjoint_left.mp u.slots (hi.1 _ ha) (gi.1 _ hb)

omit u in
lemma up_fresh {v : Arena S B} {a b : Batch B.N} (f : Fresh v.wharf.st.U a b) :
    Fresh (v.turret.station v.wharf.st).U (v.turret.parcel B a) (v.turret.parcel B b) :=
  (v.turret.snd _).eventually f

lemma seed {s : w.Seed} :
    PIT.Parcel B x.wharf.st w.hedge.roles (s.grain.sheet (0 : x.P.Yaw)) :=
  (congrArg (fun t => PIT.Parcel B t _ _) u.yard).mp ((u.grown s).parcel 0)

end Ready

def back (v : Arena S B) := fun i => (v.wharf.roles i)ᶜ


private lemma parcel_up {r : Roles I} (h : WharfLe x.wharf v.wharf)
    (l : Legacy v.turret B x.P.Yaw v.Yaw)
    (t : ∀ᶠ i in v.wharf.st.U.f, r i ⊆ back v i)
    {q} (a : PIT.Parcel B x.wharf.st r q) :
    PIT.Parcel (v.turret.machine B) (v.turret.station v.wharf.st) (back v ∘ Prod.snd) (l.sheet q) := by
  have k : WharfLe { x.wharf with roles := r } { v.wharf with roles := back v } :=
    { uf := h.uf, eq_K := h.eq_K, sub := h.sub, roles := t, region := h.region }
  exact k.parcel l a

variable {z : Stamp B}

namespace Ready

variable (u : w.Ready p)
include u

lemma joint_pre (s : w.Seed) :
    PIT.Parcel (v.turret.machine B) (v.turret.station v.wharf.st) (back v ∘ Prod.snd)
       (w.context p z s).pre := by
  have k := parcel_up u.fits.left (v.legacy p.left)
    (u.seed_role.mono (fun i g => g.le_compl_right)) (u.seed (s := s))
  have l := parcel_up u.fits.right (v.legacy p.right)
    (Eventually.of_forall fun _ => Set.Subset.rfl) u.satellite
  exact k.mul l (up_fresh (u.across (u.seed (s := s)).allowed u.satellite.allowed))

lemma joint_global (f : w.Sibling (v := v) z) (a : v.Bids) (s : w.Seed) :
    (w.context p z s).Global (v.edict a) := by
  have j := Turret.final (R := v.turret) f.final
  have k := u.joint_pre (z := z) s
  refine ⟨⟨j.1, k.free, j.2 _ k.allowed k.usage.spare⟩, fun t h =>
    ⟨?_, j.2 _ h.allowed h.usage.spare⟩⟩
  filter_upwards [k.usage.roles, h.usage.roles] with i b c
  exact Finset.disjoint_left.mpr fun _ e g => b _ e (c _ g)


end Ready

lemma context_width (s : w.Seed) :
    (w.context p z s).sheet.tag.width = s.grain.width + w.satellite.width :=
  zero_add _

lemma context_yaw (s : w.Seed) : (w.context p z s).sheet.tag.yaw = 0 := by
  change 0 + ((v.legacy p.left).yaw 0 + (v.legacy p.right).yaw 0) = 0
  simp

variable {a : v.Bids}

lemma lit_pair (s : w.Seed) (q : (v.edict a).Packet) :
    w.LitPair p a z s q ↔
    v.head.live (s.grain.width + w.satellite.width + q.val.tag.width) q.val.tag.yaw := by
  change v.head.live ((w.context p z s).sheet.tag.width + _) ((w.context p z s).sheet.tag.yaw + _)
    ↔ _
  rw [context_width, context_yaw, zero_add]

namespace Ready

variable (u : w.Ready p)
include u

lemma lit_forward {s t : w.Seed} (k : s.Forward t) {q}
    (h : w.LitPair p a z s q) : w.LitPair p a z t q := by
  rw [lit_pair] at h ⊢
  by_cases e : t.grain.width = s.grain.width
  · rwa [e]
  have j := u.fits.saddle.left.source.live_hor
    (x := t.grain.width - s.grain.width)
    (fun i hi => by simp [u.supports _ i hi])
    (sub_nonneg.mpr (u.width_le k)) (sub_ne_zero.mpr e)
  have l := u.fits.saddle.left.live_add _ h j
  rwa [map_zero, add_zero, add_comm _ (_ - _), ← add_assoc, ← add_assoc,
    sub_add_cancel] at l

lemma lit_wide : Wide (w.LitPair p a z) :=
  fun _ _ _ h _ => u.lit_forward (Yard.forward h)

variable (f : w.Sibling (v := v) z)
include f

lemma lit {s q} (h : w.LitPair p a z s q) :
    Lit (v.edict a).st v.head (w.parcel p z s q.val) :=
  let c := u.joint_global f a s
  c.lit (Edict.parcel q) (c.use _ q.ok) h

lemma lit_tail (g : (v.edict a).Basic) (s : w.Seed) :
    (v.test a).Tail (w.LitPair p a z s) :=
  (u.joint_global f a s).toOK.tail g.heading

end Ready

end Kiosk

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
