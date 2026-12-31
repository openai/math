module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glyph

/-!
# Frame arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections

variable {L : ℝ} {t : Terrain} {B C D : t.Frame L}

namespace SplitFrame
variable (h : SplitFrame B C D)
include h

lemma len : B.val.band.len = C.val.band.len + D.val.band.len := by
  simp only [FBand.len,h.lo,h.mid,h.hi]
  ring

lemma mass : B.val.mass = C.val.mass + D.val.mass := by
  rw [Box.mass, Box.mass, Box.mass, h.len, mul_add, h.cage, h.dage]

end SplitFrame

lemma frame_split (B : t.Frame L) {x : ℝ}
    (hl : B.val.band.lo < x) (hu : x < B.val.band.hi) :
    ∃ C D, SplitFrame B C D ∧ C.val.band.hi = x := by
  have hs := B.val.band.short
  have ht := B.property
  unfold FBand.len at ht
  have h₁ : x - B.val.band.lo < 2*t.L := by linarith
  have h₂ : B.val.band.hi - x < 2*t.L := by linarith
  exact ⟨⟨B.val.withBand ⟨_,_,hl,by linarith⟩,h₁⟩,
    ⟨B.val.withBand ⟨_,_,hu,by linarith⟩,h₂⟩,
    ⟨⟨⟨le_rfl,hu.le⟩,le_rfl⟩,⟨⟨hl.le,le_rfl⟩,le_rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

lemma split_len (B : t.Frame L) {x : ℝ} (hx : 0 < x) (hs : x < B.val.band.len) :
    ∃ C D, SplitFrame B C D ∧ C.val.band.len = x := by
  obtain ⟨C,D,h,hm⟩ := frame_split B (lt_add_of_pos_left _ hx) (lt_sub_iff_add_lt.mp hs)
  exact ⟨C,D,h, by rw [FBand.len, hm, h.lo, add_sub_cancel_right]⟩

lemma extend_frame (hL : t.L ≤ L) (B : t.Frame L) (hb : B.val.band.len ≤ t.L) :
    ∃ C : t.Frame L, B ≤ C ∧ C.val.band.len = t.L ∧ C.val.age = B.val.age ∧
      C.val.band.lo = B.val.band.lo := by
  let I : FBand L :=
    ⟨_,_, lt_add_of_pos_left B.val.band.lo t.L_pos, by simpa using hL⟩
  have h : I.len = t.L := add_sub_cancel_right ..
  have h' : I.len < 2*t.L := by linarith [t.L_pos]
  exact ⟨⟨B.val.withBand I,h'⟩, ⟨⟨le_rfl, sub_le_iff_le_add.mp hb⟩,le_rfl⟩, h, rfl, rfl⟩

lemma all_frames (hL : t.L ≤ L) {U : t.Frame L → Prop}
    (hbase : ∀ B, B.val.band.len = t.L → U B)
    (hsmall : ∀ {B C}, C ≤ B → U B → U C)
    (hsplit : ∀ {B C D}, SplitFrame B C D → U C → U D → U B) :
    ∀ B, U B := by
  have hs (B) (hb : (B : t.Frame L).val.band.len ≤ t.L) : U B := by
    obtain ⟨C,h,hc,_⟩ := extend_frame hL B hb
    exact hsmall h (hbase _ hc)
  intro B
  rcases le_or_gt B.val.band.len t.L with h | h
  · exact hs B h
  obtain ⟨C,D,h,hc⟩ := split_len B t.L_pos h
  exact hsplit h (hbase C hc) (hs D (by linarith [B.property,h.len]))

end OAI.NumberTheory.Langlands.GaloisReciprocity
