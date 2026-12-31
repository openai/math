module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Eyepiece
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Monocle.Rebate

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-! # Through a tooth and the zero-yaw match -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false


variable {σ : Type} [Fintype σ] {d : σ → ℕ}

namespace Eyepiece

variable {G : Graph} {e : G.Map (x.scene U F m).seed}
    (k : Eyepiece e t a d) (v : Monocle t U F a m)

abbrev seat (p : (jaw t a e).Obj) (i) :=
  k.pay.plate (t.bill U F a m) ((endow t a e).obj p) i

abbrev perch (w : G.Obj) (i) :=
  k.ab.plate (bare x U F m) (e.obj w) i

lemma seat_width (w : G.Obj) y i :
    (k.seat (w,y) i).tag.width = (k.perch w i).tag.width :=
  congrArg (_ + ·) (k.width i)

lemma seat_yaw (w : G.Obj) y i :
    (k.seat (w,y) i).tag.yaw = y := by
  change 0 + y + (k.tag i).yaw = y
  rw [k.zero,zero_add,add_zero]

lemma paid_live (w : G.Obj) y i
    (h : XP.Live F a (k.perch w i).tag.width y) : k.paidRoll.live (w,y) i := by
  change XP.Live F a (k.seat (w,y) i).tag.width (k.seat (w,y) i).tag.yaw
  rw [seat_width,seat_yaw]; exact h

variable {w : G.Obj} {i : Line ℚ d}
    {n : ℕ} (ha : 0 < a) (pr : (t.bill U F a m).Stocked n)


include pr

lemma value {p} (l : k.paidRoll.live p i) : Monocle.Val U F a m (k.seat p i) :=
  ((k.valid.loaded pr.toSetup).lit l).valuable (by exact le_rfl) pr.basic.heading

include ha

lemma free (l : k.bareRoll.live w i) : Monocle.Val U F a m (k.seat (w,0) i) :=
  k.value pr (k.paid_live _ _ _ (live_zero ha l))

omit pr ha in
lemma stroke_entry {u w} (α : (x.scene U F m).seed.edge u w) (i) :
    k.pay.stroke (t.bill U F a m) ((t.entrance U F a m).map α) i =
      k.ab.stroke (bare x U F m) α i := by
  cases α <;> rfl

def join :
    ((k.paidRoll.pre (clasp t a e)).post v.see.inRoll).Match k.bareRoll where
  live l := k.paid_live _ _ _ (live_zero ha l)
  iso _ _ l := v.feeIso (k.free ha pr l) (k.seat_yaw ..)
  test w _ _ f l l' :=
    v.natural_fee (k.free ha pr l) (k.free ha pr l')
      (v.whole _ (k.seat_yaw ..))
      (k.ab.nav (bare x U F m) (e.obj w) f)
  edge α i l l' := by
    have h := v.natural_fee (k.free ha pr l) (k.free ha pr l')
      (v.whole _ (k.seat_yaw ..))
      (k.ab.stroke (bare x U F m) (e.map α) i)
    change v.see.map ((t.bill U F a m).reader.map _ _
      (k.pay.stroke (t.bill U F a m) ((t.entrance U F a m).map (e.map α)) i)) ≫ₐ _ = _
    erw [k.stroke_entry]
    exact h

lemma redeem {y : ℚ} (hy : 0 ≤ y)
    (l : k.bareRoll.live w i) (j : k.paidRoll.live (w,y) i) :
    v.see.map (k.paidRoll.stroke (tooth t a e w hy) i) ≫ₐ ((k.join v ha pr).iso w i l).hom =
      v.fee (k.value pr j) := by
  change _ ≫ₐ v.ι _ ≫ₐ _ = _
  erw [← Mor.seq_assoc]
  have h :=
    v.rebate_stamp (s := (k.seat (w,y) i).tag) (u := (k.seat (w,0) i).tag)
       k.ab.stamp.batch ((bare x U F m).grove.grain (e.obj w).1)
      (k.ab.ruler.reel.packet i)
      (k.value (p := (w,y)) (i := i) pr j) (k.free (w := w) (i := i) ha pr l) (k.seat_yaw ..)
  exact congrArg (· ≫ₐ _) h

end Eyepiece
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
