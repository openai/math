module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate
public import OAI.NumberTheory.Langlands.PortPiece
public import OAI.NumberTheory.Langlands.EN.ReadingDefs
import OAI.NumberTheory.Langlands.EN.ReadLine
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Thermal and tag identities in a static climate

Via `readLine`. Hot lines depend on fibers, cold on write orbits.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Climate

open Langlands

open Langlands.EN Langlands.Lab

variable {S : Static} {C : Climate S}
variable {A B D : Alphabet}

private theorem run_null (S : Static) (p : Port A B) : S.run p 0 = 0 := by
  apply Score2.ext
  funext t
  rw [Rack.ge_run]
  simp only [Score2.toScore_zero, Score.zero_def, Score.ge_constant]
  split <;> simp

variable (h : C.Valid)
include h

theorem Valid.isometry : Isometry (C.embed (A := A)) := Isometry.of_dist_eq h.dist_embed

theorem Valid.pairing_embed (x y : State C.G A) :
    pairing (C.embed x) (C.embed y) = pairing x y := by
  unfold pairing
  rw [← h.embed_zero A, h.dist_embed, h.dist_embed, h.dist_embed]

theorem Valid.embed_dilate (x : State C.G A) (s : ℝ) :
    C.embed (dilate s x) = (C.embed x).scale s := by
  have := h.cone
  rw [h.isometry.dilate (h.embed_zero A), Score2.dilate_eq]

theorem Valid.embed_coneAdd (x y : State C.G A) :
    C.embed (coneAdd x y) = C.embed x + C.embed y := by
  have := h.cone
  rw [h.isometry.coneAdd (h.embed_zero A), Score2.coneAdd_eq]

theorem Valid.embed_tens_zero (x : State C.G A) (B : Alphabet) :
    C.embed (x ⊗ₑ (0 : State C.G B)) = S.run (.left A B) (C.embed x) := by
  rw [h.embed_tens, h.embed_zero, run_null, add_zero]

theorem Valid.embed_zero_tens (A : Alphabet) (y : State C.G B) :
    C.embed ((0 : State C.G A) ⊗ₑ y) = S.run (.right A B) (C.embed y) := by
  rw [h.embed_tens, h.embed_zero, run_null, zero_add]

theorem Valid.embed_extend (p : Piece B A) (x : State C.G A) :
    C.embed (push p.coord.symm (x ⊗ₑ 0)) = S.run p.port (C.embed x) := by
  rw [h.embed_push, h.embed_tens_zero, Piece.port, Rack.run_trans]

theorem Valid.run_embed (p : Port A B) (x : State C.G A) :
    S.run p (C.embed x) = C.embed (push p.piece.coord.symm (x ⊗ₑ 0)) := by
  rw [h.embed_extend, Port.piece_port]

theorem Valid.embed_readLine (p : Piece B A) (t : ℝ) :
    C.embed (readLine C.G p t) = C.tag p.port t :=
  h.embed_extend p _

theorem Valid.tag_eq (p : Port A B) (t : ℝ) :
    C.tag p t = C.embed (readLine C.G p.piece t) :=
  h.run_embed p _

theorem Valid.embed_warm (x : State C.G A) (t : ℝ) :
    C.embed (warm x t) = C.embed x + C.thermal A t := by
  have := h.cone
  rw [← coneAdd_anchor, h.embed_coneAdd, thermal]

theorem Valid.thermal_zero (A : Alphabet) : C.thermal A 0 = 0 := by
  rw [thermal, anchor_zero, h.embed_zero]

theorem Valid.thermal_prod (A B : Alphabet) (t : ℝ) :
    C.thermal (A.prod B) t = C.tag (.left A B) t + C.tag (.right A B) t := by
  rw [thermal, anchor_prod, h.embed_tens]
  rfl

theorem Valid.run_thermal_gate (g : A.Gate B) (t : ℝ) :
    S.run g.port (C.thermal A t) = C.thermal B t := by
  rw [thermal, ← h.embed_push, push_anchor, thermal]

theorem Valid.thermal_add (A : Alphabet) (s t : ℝ) :
    C.thermal A (s+t) = C.thermal A s + C.thermal A t := by
  rw [thermal, ← warm_anchor, h.embed_warm]
  rfl

theorem Valid.tag_zero (p : Port A B) : C.tag p 0 = 0 := by
  rw [h.tag_eq, readLine_zero, h.embed_zero]

theorem Valid.scale_tag (p : Port A B) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (C.tag p t).scale s = C.tag p (s*t) := by
  have := h.cone
  rw [h.tag_eq, h.tag_eq, ← h.embed_dilate, dilate_readLine _ _ _ hs]

theorem Valid.run_embed_add (p : Port A B) (x y : State C.G A) :
    S.run p (C.embed x + C.embed y) = S.run p (C.embed x) + S.run p (C.embed y) := by
  have := h.cone
  rw [← h.embed_coneAdd, h.run_embed, h.run_embed, h.run_embed, ← h.embed_coneAdd,
    ← push_coneAdd, coneAdd_tens, coneAdd_zero]

theorem Valid.tag_add (p : Port A B) (s t : ℝ) :
    C.tag p (s+t) = C.tag p s + C.tag p t := by
  rw [Climate.tag, h.thermal_add, thermal, thermal, h.run_embed_add]
  rfl

theorem Valid.dist_tag (p : Port A B) (s t : ℝ) :
    dist (C.tag p s) (C.tag p t) = |s-t| * Real.sqrt (Real.log (Nat.card A)) := by
  rw [h.tag_eq, h.tag_eq, h.dist_embed, dist_readLine, h.hasRate, one_mul]

theorem Valid.pairing_tag (p : Port A B) (s t : ℝ) :
    pairing (C.tag p s) (C.tag p t) = s * t * Real.log (Nat.card A) := by
  rw [h.tag_eq, h.tag_eq, h.pairing_embed, readLine, readLine, pairing_push,
    pairing_tens, pairing_anchor, lon_anchor, pairing_zero, h.hasRate]
  ring

theorem Valid.pairing_tag_thermal (p : Port A B) (s t : ℝ) :
    pairing (C.tag p s) (C.thermal B t) = s * t * Real.log (Nat.card A) := by
  rw [h.tag_eq, thermal, h.pairing_embed, pairing_anchor, lon_readLine, h.hasRate]
  ring

theorem Valid.pairing_run_embed (p : Port A B) (x y : State C.G A) :
    pairing (S.run p (C.embed x)) (S.run p (C.embed y)) = pairing x y := by
  rw [h.run_embed, h.run_embed, h.pairing_embed, pairing_push, pairing_tens, pairing_zero, add_zero]

theorem Valid.pairing_tag_trans (p : Port A B) (q : Port B D) (s t : ℝ) :
    pairing (C.tag (p.trans q) s) (C.tag q t) = s * t * Real.log (Nat.card A) := by
  rw [tag_trans, h.tag_eq, Climate.tag, thermal, h.pairing_run_embed, pairing_anchor,
    lon_readLine, h.hasRate]
  ring

theorem Valid.pairing_tag_apart {p : Port A D} {q : Port B D} (a : p.Apart q) (s t : ℝ) :
    pairing (C.tag p s) (C.tag q t) = 0 := by
  conv_lhs =>
    arg 1
    rw [← a.left_pair]
  conv_lhs =>
    arg 2
    rw [← a.right_pair]
  rw [tag_trans, tag_trans, Climate.tag, Climate.tag, thermal, thermal,
    ← h.embed_tens_zero, ← h.embed_zero_tens, h.pairing_run_embed, pairing_tens,
    pairing_zero, zero_pairing, add_zero]

theorem Valid.tag_joint {p : Port A D} {q : Port B D} (a : p.Apart q) (t : ℝ) :
    C.tag a.pair t = C.tag p t + C.tag q t := by
  conv_rhs =>
    lhs
    rw [← a.left_pair, tag_trans]
  conv_rhs =>
    rhs
    rw [← a.right_pair, tag_trans]
  rw [Climate.tag, h.thermal_prod, h.tag_eq, h.tag_eq, h.run_embed_add]

theorem Valid.tag_cancel_joint {p : Port A D} {q : Port B D} (a : p.Apart q) (t : ℝ) :
    C.tag p t = C.tag a.pair t + C.tag q (-t) := by
  have := h.cone
  conv_lhs => rw [← a.left_pair, tag_trans]
  conv_rhs =>
    rhs
    rw [← a.right_pair, tag_trans]
  simp only [Climate.tag, thermal, ← h.embed_tens_zero, ← h.embed_zero_tens]
  rw [← h.run_embed_add, ← h.embed_coneAdd, anchor_prod, coneAdd_tens,
    coneAdd_zero, coneAdd_anchor, warm_anchor, add_neg_cancel, anchor_zero]

theorem Valid.tag_via_compl (p : Piece B A) (t : ℝ) :
    C.tag p.port t = C.thermal B t + C.tag p.compl.port (-t) := by
  rw [h.tag_cancel_joint p.apart, p.apart_pair, Climate.tag, h.run_thermal_gate]

theorem Valid.tag_eq_hot {p : Port A D} {q : Port B D} {t : ℝ} (ht : 0 ≤ t)
    (hpq : ∀ x y, p.get x = p.get y ↔ q.get x = q.get y) :
    C.tag p t = C.tag q t := by
  rw [h.tag_eq, h.tag_eq, readLine_eq _ _ q.piece _ ht]
  intro x y
  simpa only [Port.piece_apply] using hpq x y

theorem Valid.tag_eq_cold {p : Port A D} {q : Port B D} {t : ℝ} (ht : t ≤ 0)
    (hpq : ∀ x y, p.Orbit x y ↔ q.Orbit x y) :
    C.tag p t = C.tag q t := by
  rw [← p.piece_port, ← q.piece_port, h.tag_via_compl, h.tag_via_compl q.piece]
  congr 1
  exact h.tag_eq_hot (neg_nonneg.mpr ht) fun x y ↦ by
    simpa only [Piece.get_port, ← Port.orbit_iff_compl] using hpq x y

end OAI.NumberTheory.Langlands.GaloisReciprocity.Climate
