module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Equipment
public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.Examiner
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Assembly
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Score span theorem for a single scanner

The span bound is fractional, and uniform over all the stamped cuts.
Only the anchor wire and numeric score card are needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan

open CategoryTheory.Langlands
open scoped Ac

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]

variable {N : Ac.{0}} [Tensor N]
variable {J : TFun N (FB C)}

open Filter Real

variable {X Y W : FB C} {m : Micro} (e : Examiner m X)

private def lay (Y W : FB C) : IsoA (((e.A ⊗ₒ Y) ⊗ₒ W) ⊗ₒ e.B) (X ⊗ₒ (Y ⊗ₒ W)) :=
  let P := Y ⊗ₒ W
  ((tAssoc ..).tensor (.refl _)).trans <|
    (tAssoc e.A P e.B).trans <|
    ((IsoA.refl e.A).tensor (tBraid ..)).trans <|
    (tAssoc ..).symm.trans <|
    e.iso.symm.tensor (.refl _)

private def P (Y : FB C) (s y : ℝ) : Cut (e.A ⊗ₒ Y) :=
  rect (e.anchor.ge (y+s)) ⊤

private lemma mp (Y : FB C) (s : ℝ) : Antitone (P e Y s) :=
  fun _ _ le => rect_mono (e.anchor.ge_antitone (by linarith)) le_rfl

private lemma allows {F : ℝ → Cut X} (card : e.Card F) (s y : ℝ) :
    rect (rect (P e Y s y) ⊤) (card.rem (-y)) ≤
      ship (lay e Y W).inv (rect (F s) ⊤) := by
  let G := rect (e.anchor.ge (y+s)) (card.rem (-y))
  have le : ship e.iso.inv G ≤ F s := by
    have h : G ≤ ship e.iso.hom (F s) := by
      have h := card.incl s (y+s)
      rw [show s - (y+s) = -y by ring] at h
      exact h
    exact (ship_mono _ h).trans (ship_inv ..).le
  rw [← ship_inv (lay e Y W) (rect (rect _ _) _)]
  apply ship_mono
  unfold P
  change ship (((tAssoc ..).hom ▷ₐ _) ≫ₐ (tAssoc ..).hom ≫ₐ
    (_ ◁ₐ (tBraid ..).hom) ≫ₐ (tAssoc ..).inv ≫ₐ e.iso.inv ▷ₐ _) _ ≤ _
  rw [ship_seq, ship_rect, ship_assoc, rect_top, ship_id, ship_seq, ship_assoc,
    ship_seq, ship_rect, ship_id, ship_braid, ship_seq, ship_assoc', ship_rect, ship_id]
  exact rect_mono le le_rfl

private lemma from_leg {Z : FB C} (i : Mor Z ((e.A ⊗ₒ Y) ⊗ₒ W))
    (S : Cut X) (U : Cut (Z ⊗ₒ e.B))
    (le : ship (i ▷ₐ e.B) U ≤ ship (lay e Y W).inv (rect S ⊤)) :
    ship (i ▷ₐ e.B ≫ₐ (lay e Y W).hom) U ≤ rect S ⊤ := by
  rw [ship_seq]
  exact (ship_mono _ le).trans (ship_hom ..).le

variable [Subsingleton (Eval C)]

private lemma rank_P (Y : FB C) (s y : ℝ) :
    rk (P e Y s y) = area Y * pilot e.a (y+s) := by
  rw [P, rank_rect, rank_top, ← Score.law_real_Ici, e.law, mul_comm]
  rfl

lemma scanner (E : Equipment J) (ve : Wired J e.A) {D q s : ℝ}
    (paid : Paid m D q) (bound : |s| ≤ D) :
    ∃ L : Span X, L.Rates J (exp (-s)) ∧
      ∀ F, e.Stamp F → L.Fits q (F 0) (F s) := by
  obtain ⟨x, b, band, l, r⟩ := paid _ _ e.large e.split s bound
  obtain ⟨A, va, aa⟩ := E.supply _ (exp_pos (-s)).le
  obtain ⟨B, vb, ab⟩ := E.supply _ zero_le_one
  have bill : Band (fun y => rk (P e A 0 y)) (fun y => rk (P e B s y))
      (remainder m e.b) x b := by
    simp only [rank_P, add_zero, aa, ab, one_mul]
    exact band
  have := E.ne
  obtain ⟨W, ⟨vw, aw⟩, Z, i, j, hi, hj, pay⟩ :=
    (E.good.and (bill.assemble (mp ..) (mp ..) E (ve.tensor va) (ve.tensor vb))).exists
  have left : area (A ⊗ₒ W) = exp (-s) := by rw [area_tensor, aa, aw, mul_one]
  have right : area (B ⊗ₒ W) = 1 := by rw [area_tensor, ab, aw, mul_one]
  refine ⟨⟨_, _, _, _, _,
    (hi.1.tensor_right e.B).seq (lay e A W).hom_isIso.strictMono,
    (hj.1.tensor_right e.B).seq (lay e B W).hom_isIso.strictMono⟩,
    ⟨left, right, vb.tensor vw⟩, ?_⟩
  rintro F ⟨c⟩
  have ranks (y : ℝ) : rk (c.rem (-y)) = c.wt * remainder m e.b y := by
    rw [c.part, remainder, sub_eq_add_neg]
    rfl
  obtain ⟨U, ui, uj, ru⟩ :=
    pay e.B c.wt (fun y => c.rem (-y)) ranks _ _ (allows e c 0) (allows e c s)
  refine ⟨U, from_leg e _ _ _ ui, from_leg e _ _ _ uj, ?_, ?_⟩
  · rw [left, c.full, ru]
    rw [mul_assoc, mul_comm (m.leafTail 0), mul_left_comm]
    exact mul_le_mul_of_nonneg_left l c.nonneg
  · rw [right, mul_one, c.full, ru, mul_left_comm]
    exact mul_le_mul_of_nonneg_left r c.nonneg

end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
