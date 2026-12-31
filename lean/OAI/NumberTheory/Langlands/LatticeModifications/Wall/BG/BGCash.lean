module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG.BGSong
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Minor

/-! # Horizontal degree -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG

open AlgebraicGeometry.Langlands

open AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Special O}
  {D : CFF.FunctionField R.k} {T : Finset D.Places} (b : BG X D T)

open QC.Line

theorem degree_char (c : X.gd.Char) :
    b.degree (EPicR.cls c.line) = ∑ w ∈ T, (D.ord w (c.fn (b.arrow w)) : ℝ) := by
  rw [degree,b.song.degreeR_cls_sum c.line (show (1 : D.Gen) ≠ 0 from one_ne_zero) T]
  · refine Finset.sum_congr rfl fun w _ => congrArg Rat.cast ?_
    rw [b.song.order_eq c.line w (Frame.one _), Frame.one_map]
    exact congrArg _ (mul_one _)
  intro w hw
  have hy : X.space.map (D.locGen w) (b.song.loc w) = b.song.gen := by
    rw [← (b.song.edge w).2,show b.song.arrow w = _ from b.arrow_off w hw, X.gd.tgt_id]
    rfl
  rw [b.song.order_off c.line w (b.arrow_off w hw) (Frame.one _) hy, Frame.one_map]
  exact D.ord_one _

theorem degree_cash (h : (1 : ℕ∞) ≤ O.level) (v : S.Panel → ℝ) :
    b.degree (X.hrz (-S.signed v)) = b.backdrop.cash v :=
  b.cash_of_degree h b.degree b.degree_char v

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG
