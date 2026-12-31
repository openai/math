module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Precursor
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Control
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Snap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Chamber.ChamberOps

/-!
# Staging one-position chambers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open GaloisReciprocity.Chamber

variable {I : Type} {U : UFrame I} {R : Type} [CommRing R] {k : ℕ} {b : Rig U R (Pen k)}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Trio
variable (d : Trio b L)

abbrev track (D : Original b) : d.rig.End := fun i _ => D i

lemma fixed_normal {D v} (h : normal b D v) : Hum (d.fixed D) v := by
  obtain ⟨s,hs,k⟩ := h
  exact d.V.hum (d.V.ok_const (fun _ _ _ => rfl))
    ⟨s,hs,k.mono fun _ hi => ⟨hi.1,fun _ => hi.2 ()⟩⟩

structure Frame (tag : ℝ → Original b) (v : ℝ) (P : Biscore L) : Prop where
  pos : (d.fixed (tag 1)).toScore = P.pos
  neg : (d.fixed (tag (-1))).toScore = P.neg
  pos_normal : normal b (tag 1) v
  neg_normal : normal b (tag (-1)) v

variable {d}

lemma normal_of {D v} (h : d.rig.Gauss (d.track D) v) : normal b D v := by
  obtain ⟨s,hs,k⟩ := h
  refine ⟨s,hs,?_⟩
  filter_upwards [k, d.V.panes] with _ hi hp
  exact ⟨hi.1, fun _ => hi.2 hp.some⟩

lemma frame_push {p v} (h : d.V.Sworn p v) (g : b.Auto) (tag : ℝ → Original b)
    (e : ∀ t, d.rig.move g (p.tag t) = d.track (tag t)) :
    d.Frame tag v (h.key.push (d.V.act g)) := by
  constructor
  · exact ((h.hot.act g).trans
      (congrArg (fun z => (d.V.out z).toScore) (e _))).symm
  · exact ((h.cold.act g).trans
      (congrArg (fun z => (d.V.out z).toScore) (e _))).symm
  · apply normal_of (d:=d)
    rw [← e]
    exact (h.hot.move g).gauss
  · apply normal_of (d:=d)
    rw [← e]
    exact (h.cold.move g).gauss

end Trio

variable (b) [Finite R]

abbrev dummy := stage b (fun _ => Unit)

def pinH (g : b.Auto) (t : ℝ) : Original b :=
  fun i => (dummy b).move g ((dummy b).back.tag t) i ()

def pinX (g : b.Auto) (A : Block R k) (t : ℝ) : Original b :=
  fun i => (dummy b).move g (((dummy b).panel A).tag t) i ()

def peg (g : b.Auto) (p : Pen k) (t : ℝ) : Original b :=
  fun i => (dummy b).move g (((dummy b).coord p).tag t) i ()

variable {b} [Nontrivial R]

namespace Trio.Dry
variable {d : Trio b L} {r} (h : d.Dry r)

omit [Nontrivial R] in
include h in
lemma session : d.V.Session r (d.u 0) d.q :=
  ⟨h.tuned,h.hidden,h.sensor,h.kick⟩

def room (g : b.Auto) : Chamber R k L := h.session.chamber.push (d.V.act g)

lemma sound (g) : (h.room g).Sound r 1 := h.session.sound.push _

lemma H (g) : d.Frame (pinH b g) r (h.room g).H :=
  frame_push (h.tuned.back h.hidden) g _ (fun _ => rfl)

lemma X (g) (A : Block R k) : d.Frame (pinX b g A) (nlen R A) ((h.room g).X A) :=
  frame_push (h.tuned.panel A) g _ (fun _ => rfl)

lemma axis (g p) : d.Frame (peg b g p) 1 ((h.room g).axis p) := by
  change d.Frame _ _ ((h.session.chamber.axis p).push _)
  rw [h.session.axis_eq]
  exact frame_push (h.tuned.coord p) g _ (fun _ => rfl)

lemma F (g) : (h.room g).F.pos = (d.col g).toScore := by
  have c := (h.tuned.well h.kick).cold.act g
  refine c.trans ?_
  rw [d.rig.cold_well]
  rfl

lemma snap (v) : h.session.chamber.Snap (h.room (b.keyLine v).shear) v :=
  ⟨fun a u j => Score.ext (funext ((h.session.shears v).row a u j)),
    fun s _ ha hu hv => Biscore.ext
      (Score.ext (funext ((h.session.shears v).pos s ha hu hv)))
      (Score.ext (funext ((h.session.shears v).neg s ha hu hv)))⟩

end Trio.Dry

omit [Nontrivial R] [Finite R] in
lemma move_one (E : b.End) : b.move 1 E = E := by
  funext i a
  exact Rack.run_refl _ _

omit [Nontrivial R] [Finite R] in
lemma move_trans (g h : b.Auto) (E : b.End) : b.move g (b.move h E) = b.move (h*g) E := by
  funext i a
  unfold Rig.move Bank.move
  rw [← Rack.run_trans]
  rfl

omit [Nontrivial R] [Finite R] in
lemma push_one {V : Voice b L} {p v} (h : V.Sworn p v) :
    h.key.push (V.act 1) = h.key :=
  Biscore.ext (by simpa only [move_one] using! h.hot.act 1)
    (by simpa only [move_one] using! h.cold.act 1)

lemma Trio.Dry.room_one {d : Trio b L} {r} (h : d.Dry r) :
    h.room 1 = h.session.chamber := by
  unfold room Voice.Session.chamber Chamber.push
  congr 1
  · exact push_one _
  · funext _; exact push_one _
  · funext _ _ _; exact push_one _
  · exact congrArg Neg.neg (push_one _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
