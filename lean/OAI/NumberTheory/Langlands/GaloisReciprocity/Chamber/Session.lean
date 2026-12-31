module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Voice.Tuned.ModRow
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Col
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Chamber
public import OAI.NumberTheory.Langlands.Biscore.BiscoreOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.PenLength
import OAI.NumberTheory.Langlands.Biscore.BiscoreSplit

/-!
# Generic voice yields a residue chamber
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Tray Table

variable {I : Type} {U : UFrame I} {k : ℕ} {R : Type} [CommRing R] [Nontrivial R]
  {b : Rig U R (Pen k)}

namespace DigitPack
variable (g : DigitPack R)

open Classical in
def lift (x : R) : g.S := if x = 0 then 0 else if x = 1 then 1 else (g.red_surj x).choose

omit [Nontrivial R] in
@[simp] lemma lift_zero : g.lift 0 = 0 := by simp [lift]
@[simp] lemma lift_one : g.lift 1 = 1 := by simp [lift]

@[simp] lemma red_lift (x) : g.red (g.lift x) = x := by
  by_cases h : x = 0
  · simp [h]
  by_cases h' : x = 1
  · simp [h']
  rw [lift, ite_eq_right h, ite_eq_right h']
  exact (g.red_surj x).choose_spec

end DigitPack

namespace Rig
variable (b)

/-- The fixed dynamic row lift used in a residue chamber. -/
def pen (a : WX R k) (u : R) (h : Bool) : b.Line .z :=
  ⟨fun i p => (b i).g.lift (mark a u h p), by simp⟩

lemma pen_lifts (a u h) : (b.pen a u h).Lifts (mark a u h) :=
  fun _ _ => DigitPack.red_lift ..

lemma pen_zone {s a u h} (m : mark a u h ∈ block s) (i) :
    (b.pen a u h).coef i ∈ zone s :=
  fun _ hj => by simp [pen, m _ hj]

end Rig

namespace Voice

variable [Finite R]
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {V : Voice b L}

omit [Nontrivial R] [Finite R] in
lemma Sings.bell {D v} (h : V.Sings D v) : Bell (V.out D).toScore v :=
  ⟨h.hum.nonneg, by simpa [V.rank] using h.hum.law⟩

structure Session (V : Voice b L) (r : ℝ) (z : b.Sensor) (q : b.Kick) : Prop where
  tuned : V.Tuned r
  hid : V.Hidden
  row : V.Row .z z
  col : V.Column .u q

namespace Session

variable {z : b.Sensor} {q : b.Kick} {r : ℝ} (s : V.Session r z q)

def chamber : Table.Chamber R k L where
  H := (s.tuned.back s.hid).key
  X A := (s.tuned.panel A).key
  D a u h := (s.tuned.pick s.row (b.pen a u h)).key
  F := -(s.tuned.well s.col).key

lemma block_eq (t) : s.chamber.X (block t) = (s.tuned.axes t).key :=
  s.tuned.key_panel_zone t

lemma axis_eq (p) : s.chamber.axis p = (s.tuned.coord p).key :=
  (s.block_eq _).trans (s.tuned.key_axes_singleton p)

lemma erase_axes (t) (ht : (.z : Pen k) ∉ t) (a u c v h)
    (e : ∀ p ∉ t, mark c v h p = mark a u h p) :
    (s.chamber.X (block t)).pos + (s.chamber.D a u h).pos =
      (s.chamber.X (block t)).pos + (s.chamber.D c v h).pos := by
  rw [s.block_eq]
  apply s.tuned.erase_axes s.row _ _ ht
  intro i p hp
  simp [Rig.pen, e p hp]

lemma contrast (a c) :
    ((s.chamber.D a 0 false).pos + (s.chamber.D c 0 true).pos) +
      (s.chamber.axis .z).neg =
    (s.chamber.ray (nib .j + wav (c - a))).pos := by
  let v := b.pen a 0 false
  let y := b.pen c 0 true
  let w : b.Line .j := ⟨y.coef, by simp [y, Rig.pen]⟩
  have hv (i) : v.coef i .j = 0 := by simp [v, Rig.pen]
  let d : b.Line .j :=
    ⟨fun i => w.coef i - v.coef i, by simp [w.pivot, hv]⟩
  have hd (i) : d.coef i .z = 0 := by simp [d, w, y.pivot, v.pivot]
  have lift : d.Lifts (nib .j + wav (c-a)) := by
    intro i p
    cases p <;> simp [d, w, v, y, Rig.pen]

  have hot : (y.pick z).tag 1 = (w.pick z).tag 1 :=
    Rig.Pick.hot (fun _ _ _ _ => by rw [y.same, w.same])
  have e : (s.chamber.D c 0 true).pos = V.read (w.pick z) 1 :=
    congrArg (fun D => (V.out D).toScore) hot
  rw [e, s.axis_eq]
  exact s.tuned.contrast s.row v w d hv hd (fun _ => (sub_add_cancel ..).symm) lift

lemma sound : s.chamber.Sound r 1 := by
  constructor
  · intro A
    exact (s.tuned.back s.hid).comm (s.tuned.panel A) (b.apart_back_front _)
  · intro A B t a c
    exact (s.tuned.panel A).comm (s.tuned.panel B) (b.apart_panel t a c)
  · intro t A a
    rw [s.block_eq]
    exact (s.tuned.axes t).comm_sub (s.tuned.panel A) (b.panel_sub a)
  · rw [mul_one]; exact (s.tuned.back s.hid).hot.bell
  · intro A
    rw [mul_one]; exact (s.tuned.panel A).hot.bell
  · intro A B
    exact s.tuned.modular A B
  · intro a u h
    rw [s.axis_eq]
    exact congrArg (fun D => (V.out D).toScore) ((b.pen a u h).cold z)
  · rw [s.axis_eq]
    exact congrArg (fun D => (V.out D).toScore) (b.hot_well .u q)
  · intro a u h A t ax d
    have ht : .z ∉ t := by
      intro e
      simpa using d .z (by simpa using e)
    exact (s.tuned.pick s.row (b.pen a u h)).comm (s.tuned.panel A)
      ((b.panel_sub ax).apart ((b.pen a u h).apart_axes z ht (b.pen_zone d)).symm).symm
  · intro A a
    exact ((s.tuned.well s.col).comm (s.tuned.panel A) ((b.sub_well .u q).apart
      ((b.panel_sub a).apart (b.apart_peak disjoint_compl_right).symm).symm)).flip_left
  · intro a h
    exact (s.tuned.erase_hidden s.row s.hid (b.pen a 0 h)).trans
      (congrArg (V.read b.back 1 + ·) (s.tuned.pure _ (b.pen_lifts a 0 h)))
  · intro a u h
    unfold Table.Chamber.axis
    have e := s.erase_axes {.u} (by simp) a u a 0 h (by
      intro p hp
      cases p <;> simp_all)
    exact e
  · intro t a h ha
    have e := s.erase_axes (Pen.w '' t) (by simp) a 0 0 0 h (by
      intro p hp
      simp [mark, ha p hp])
    exact e
  · exact s.contrast

local notation "roots" => ({(Pen.z), Pen.j} : Set (Pen k))

omit [Nontrivial R] in
include s in
lemma peak_sworn : V.Sworn (b.peak roots) (r+2) := by
  have e := (s.tuned.back s.hid).sum (s.tuned.axes roots) (b.apart_back _)
  have c : (Nat.card roots : ℝ) = 2 := by
    classical
    simp [Nat.card_eq_fintype_card]
  rwa [c] at e

lemma peak_eq : s.chamber.peak = V.read (b.peak roots) 1 := by
  rw [Table.Chamber.peak, s.block_eq]
  exact ((s.tuned.back s.hid).read_sum (s.tuned.axes roots) (b.apart_back _) 1).symm

lemma bell_peak {A : Block R k} (ha : A ≤ block roots) (t) :
    Bell (s.chamber.peak + V.read (b.panel A) t) (r+2 + (t^2 + 2*t)*nlen R A) := by
  have c := s.peak_sworn.chord_sub (s.tuned.panel A) ((b.panel_sub ha).trans
    (b.apart_back _).sum_right) t
  rw [s.peak_eq, ← c.out]
  convert (c.sings 1).bell using 1
  ring

lemma seed : s.chamber.Seed r 1 := by
  constructor
  · intro h
    rw [s.peak_eq]
    have sub : ((b.pen 0 0 h).pick z).Sub (b.peak roots) :=
      (b.pen 0 0 h).sub_peak z (by simp) (b.pen_zone (by
        intro p hp; cases p <;> simp_all))
    exact (s.peak_sworn.comm_sub (s.tuned.pick s.row (b.pen 0 0 h)) sub).symm.1
  · rw [mul_one, s.peak_eq]
    exact s.peak_sworn.hot.bell
  · intro A ha t ht
    have e : (s.chamber.X A).pos.scale t = _ := (s.tuned.panel A).scale ht 1
    rw [e, mul_one, mul_one]
    exact s.bell_peak ha _
  · intro A ha t ht
    have e : (s.chamber.X A).neg.scale t = _ := (s.tuned.panel A).scale ht (-1)
    rw [e, mul_neg_one, mul_one]
    rw [show t^2 - 2*t = (-t)^2 + 2*(-t) by ring]
    exact s.bell_peak ha _

end Session
end Voice

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
