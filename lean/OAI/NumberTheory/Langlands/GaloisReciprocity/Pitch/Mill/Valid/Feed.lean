module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill.Puff
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.EnvelopePort
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill.Static
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
Envelope ports.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

variable {R : Arith} {E : Base} {g : Geo} {κ : Skyview g} {j : ℕ}
    {A : Alphabet} {w : ℝ} {X : Pitch.Box} {W : Window}

namespace Mill

namespace Valid

variable [R.Coherent] {C : ℝ} {o : Mill R E g κ j} (s : o.Valid C)
include s

variable {B : Alphabet} {σ : Scale} {M : ℝ}
  {y : g.F.board.Flag A} {D : g.S.Flag B} (h : o.Haze σ M y D)


open Gr

lemma prob (A) : rk (⊤ : g.F.board.Cut A) = 1 :=
  (g.F.board.rk_top A).trans s.sound.board_rank

lemma day_rank (X) : (day g j X).rank = 1 :=
  (s.sound.slot_rank (shape g j X)).mpr
    (by rw [size]; exact mul_pos (octave_pos j) X.mass_pos)

lemma dawn (X) : (day g j X).Sound ∧ (day g j X).rank = 1 :=
  ⟨g.scene_sound s.sound.toSlotLaw _, s.day_rank X⟩

lemma dusk (X) (hp : g.K.good W.p) :
    (night κ j X W).Sound ∧ (night κ j X W).rank = 1 :=
  ⟨(s.sky W hp _).sound, (s.sky W hp _).rank⟩

abbrev bd (j) (X) (y : g.F.board.Flag A) (D : g.S.Flag B) :=
  (g.stage y (shape g j X)).base D

abbrev bw (κ : Skyview g) (j) (X) (W) (y : g.F.board.Flag A) (D : g.S.Flag B) :=
  ((κ W (physical j X)).stage y).base D

omit s [R.Coherent] in
lemma bd_level (t) :
    (bd j X y D).ge t = (g.F.reduce (shape g j X)).cut ((g.F.board.adjoin y D).ge t) := by
  have e : bd j X y D = (g.F.reduce (shape g j X)).flag (g.F.board.adjoin y D) :=
    (Beam.flag_adjoin ..).symm
  rw [e]
  rfl

omit s [R.Coherent] in
lemma bw_level (t) :
    (bw κ j X W y D).ge t =
      (κ W (physical j X)).beam.cut ((bd j X y D).ge t) := by
  have e : bw κ j X W y D = (κ W (physical j X)).reduce.flag (g.F.board.adjoin y D) :=
    (Beam.flag_adjoin ..).symm
  rw [e,bd_level]
  rfl

variable [E.R.Coherent]

lemma feed (hw : high j w) (hx : X.mass < w) :
    PortAt (g.F.board.adjoin y D).toScore (o.view (A.prod B)).c X.mass
      ((o.view _).box w (wide X)) (s.puff h w).ge
      (bd j X y D).toScore (o.dry w X) where
  prob := ((day g j X).rk_top _).trans (s.day_rank X)
  rank := s.dry_rank hx
  sup := s.dry_sup hx
  top := s.dry_top hx _
  le t := by
    rw [bd_level,s.puff_ge h hw]
    exact (s.spools.dry_le _ hw.ge _ _).mpr
      (h.cloud.covers (tall h hw) t _ (fits g j hx))
  hist t := by
    rw [bd_level,s.sound.rk_reduce]
    rw [show (g.F.slot (shape g j X)).rank = 1 from s.day_rank X,one_mul]

lemma feedWet (hw : high j w) (hx : X.mass < w) (hp : g.K.good W.p) :
    PortAt (g.F.board.adjoin y D).toScore (o.view (A.prod B)).c (W.len * X.mass)
      ((o.view _).sp w W.p W.a W.b ((o.view _).box w (wide X)))
      (fun t => (o.view _).sp w W.p W.a W.b ((s.puff h w).ge t))
      (bw κ j X W y D).toScore (o.wet w X W) where
  prob := ((night κ j X W).rk_top _).trans (s.dusk X hp).2
  rank := s.wet_rank hx hp
  sup := s.wet_sup hx hp
  top := s.wet_top hx hp _
  le t := by
    rw [bw_level,s.wet_beam hx hp]
    exact s.sp_mono hw.pos.le _ W (s.feed h hw hx |>.le t)
  hist t := by
    rw [bw_level,(s.sky W hp _).rk_beam]
    exact s.feed h hw hx |>.hist t

lemma lowerBox (hw : high j w) {Z : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box 0.54}
    (hz : Z.mass < w) (hl : Z.band.len < 0.01) (t) :
    rk ((g.F.board.adjoin y D).ge t) * Z.mass ≤
      (o.view (A.prod B)).c * rk ((o.view _).box w Z ⊓ (s.puff h w).ge t) := by
  have hh : Z.band.len ≤ bandwidth := hl.le.trans (by norm_num [bandwidth])
  let X : Pitch.Box := ⟨⟨_, _, Z.band.lt, hh⟩, Z.age, Z.pos⟩
  exact (s.feed h hw (X := X) hz).box (inv_nonneg.mpr (octave_pos j).le) t

end Valid
end Mill
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
