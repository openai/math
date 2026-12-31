module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Frame

/-!
# Row spectra and pitch interaction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open GaloisReciprocity.Chamber
variable {I : Type} {U : UFrame I} {R : Type} [CommRing R] {k : ℕ} {b : Rig U R (Pen k)}

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Trio
variable {d : Trio b L} [Finite R] {r : ℝ} {c : ℤ → R} {N : ℕ} {n : ℤ}

structure Live (d : Trio b L) (r : ℝ) (n : ℤ) : Prop where
  tuned : d.V.Tuned r
  sensor : d.V.Row .z (d.u n)
  kick : d.V.ok (d.rig.col .u d.q)

lemma Dry.live (h : d.Dry r) : d.Live r 0 := ⟨h.tuned,h.sensor,h.kick.ok⟩

lemma Wet.live (h : d.Wet r c N) (n) : d.Live r n := ⟨h.tuned,h.sensor n,h.kick⟩

namespace Live
variable (h : d.Live r n)

include h

lemma sings_row : d.V.Sings (d.rig.row .z (d.u n)) 1 :=
  ⟨h.sensor.ok,h.tuned.rates.gauss_row ..⟩

lemma sings_col : d.V.Sings (d.rig.col .u d.q) 1 :=
  ⟨h.kick,h.tuned.rates.gauss_col ..⟩

lemma row (g) : Hum (d.row g n) 1 := (h.sings_row.move g).hum

lemma col (g) : Hum (d.col g) 1 := (h.sings_col.move g).hum

variable [Nontrivial R]

def heard (g : b.Auto) (a : WX R k) (u : R) (m : Bool) : Biscore L :=
  (h.tuned.pick h.sensor (d.rig.pen a u m)).key.push (d.V.act g)

lemma pos (g a u m) : (d.row ((b.pen a u m).shear * g) n).toScore =
    (h.heard g a u m).pos := by
  refine Eq.symm (((h.tuned.pick h.sensor (d.rig.pen a u m)).hot.act g).trans ?_)
  erw [Rig.Line.hot, Rig.Line.endpoint, move_trans]
  rfl

lemma neg (g a u m) : (d.fixed (peg b g .z (-1))).toScore =
    (h.heard g a u m).neg := by
  refine Eq.symm (((h.tuned.pick h.sensor (d.rig.pen a u m)).cold.act g).trans ?_)
  rw [Rig.Line.cold]
  rfl

lemma respects_peg (g a u m) :
    (h.heard g a u m).Respects (d.fixed (peg b g .u 1)) := by
  have e := (h.tuned.coord .u).hot.act g
  change _ = (d.fixed (peg b g .u 1)).toScore at e
  rw [← e]
  exact (h.tuned.respects_coord h.sensor (d.rig.pen a u m) (by simp)).push _

end Live

set_option backward.isDefEq.respectTransparency.types false in
lemma Wet.periodic (h : d.Wet r c N) (g n) :
    (d.row g (n + N)).toScore = (d.row g n).toScore := by
  unfold row
  rw [← (h.live _).sings_row.act, ← (h.live _).sings_row.act, h.period]

variable [Nontrivial R]

lemma Wet.respects_col (h : d.Wet r c N) (g n a m) :
    ((h.live n).heard g a (c n) m).Respects (d.col g) := by
  obtain ⟨v,l,p⟩ := h.interact n a m
  have e : (h.tuned.pick (h.sensor n) (d.rig.pen a (c n) m)).key =
      (h.tuned.pick (h.sensor n) v).key := by
    refine Biscore.ext (h.tuned.lift (h.sensor n) _ _ (d.rig.pen_lifts _ _ _) l) ?_
    rw [Voice.Sworn.neg,Voice.Sworn.neg]
    unfold Voice.read
    rw [Rig.Line.cold,Rig.Line.cold]
  unfold Live.heard col
  erw [e, ← (h.live n).sings_col.act]
  exact (h.tuned.respects_col (h.sensor n) v (by simp) h.kick p).push _

lemma Dry.heard (h : d.Dry r) (g a u m) :
    h.live.heard g a u m = (h.room g).D a u m := rfl

end Trio

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
