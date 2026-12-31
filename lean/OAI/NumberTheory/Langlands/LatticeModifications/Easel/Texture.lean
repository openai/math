module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Brush.Bristle
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit

/-!
# Sizes of brush strokes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply

namespace Dials

variable (h : Dials)

lemma M_pos : 0 < h.M := pow_pos (by decide) _

lemma z_pos : 0 < h.z := inv_pos.mpr (Nat.cast_pos.mpr h.M_pos)

lemma beta_pos : 0 < h.beta := inv_pos.mpr (by positivity)

lemma enlarged_pos : 0 < h.enlarged := by
  apply mul_pos _ h.z_pos
  exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr <|
    mul_pos (Nat.cast_pos.mpr h.M_pos) (add_pos (mesh_pos _) h.beta_pos))

lemma step_pos (b : Tone) : 0 < h.step b := by
  rw [step]
  split
  · exact mesh_pos _
  · exact h.enlarged_pos

end Dials

lemma stretch_pos (d : Draft) (b : Tone) : 0 < stretch d b :=
  div_pos ((dials d).step_pos _) (mesh_pos _)

def Pigment.Valid (p : Pigment) : Prop := 0 < p.head ∧ 0 < p.chip

lemma Scheme.valid (S : Scheme) (h : Dials) (t : Token) : (S.brush h t).p.Valid := by
  by_cases b : S.tone t.addr.lane = .literal <;> cases e : t.kind <;>
    simp [Pigment.Valid,brush,e,b,Dials.step_pos,thin_pos,
      oldDust,literalDust,h.beta_pos,h.z_pos]

def Pigment.foot (p : Pigment) : ℚ := ((p.k : ℚ)+1)*p.head

namespace Brush

open Finset

variable {b : Brush}

lemma plus_q (h : b.p.Valid) (j) :
    (b.plus j).badge.q = b.p.head :=
  show asWidth _ = _ from ite_eq_left h.1

lemma paid_width (h : b.p.Valid) :
    b.paid.width b.col = b.p.foot := by
  rw [Badges.width,paid,sum_image (b.plus_inj.injOn)]
  have (j : ℕ) : (b.plus j).badge.width b.col = _ :=
    (ite_eq_left (rfl : (b.plus j).badge.col = b.col) : (b.plus j).badge.width b.col = _).trans
      (plus_q h j)
  simp [this,Pigment.foot]

lemma minus_q (h : b.p.Valid) (i j) : (b.minus i j).badge.q = b.p.chip :=
  show asWidth _ = _ from ite_eq_left h.2

lemma grain_width (h : b.p.Valid) (i) :
    (b.grain i).width b.col = b.p.w.val * b.p.chip := by
  rw [Badges.width,grain,sum_image]
  · have (j : ℕ) : (b.minus i j).badge.width b.col = b.p.chip := by
      rw [Badge.width,ite_eq_left, minus_q h]; rfl
    simp [this]
  · intro _ hj _ hk e
    exact (b.minus_eq (mem_range.mp hj) (mem_range.mp hk) e).2

end Brush

end OAI.NumberTheory.Langlands.LatticeModifications.Easel
