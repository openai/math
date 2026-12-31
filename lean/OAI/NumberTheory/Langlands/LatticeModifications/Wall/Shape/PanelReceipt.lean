module

public import OAI.NumberTheory.Langlands.LatticeModifications.Paying
import OAI.NumberTheory.Langlands.LatticeModifications.ArborInvoice
import OAI.NumberTheory.Langlands.ZeroCycle

/-!
# Billing elementary panels

Combine socket receipts with the vanishing of unused factors by cycling.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Cable GhostSystem.Lat
open scoped TensorProduct

variable {R : Roster} [RelPicAPI R.p R.k]
variable (S : Shape R) (i : R.I) (j : (S.profile i).Panel)

variable [PerfectLocal R.p (S.atlas ⊤)] [PerfectLocal R.p (S.gd ⊤).arr]

lemma panel_post (e) :
    let d := EPic.pullQ S.receiptMap ((1:ℚ) ⊗ₜ[ℤ] (S.pane i j e).high.line.cls)
    (S.edgePass i j).post e = -d ∧ (S.edgePass i j).dual.post e = -d := by
  dsimp only
  have a := (S.srcLead i j).ink e
  have b := (S.dstLead i j).ink e
  have n := S.narrow_edge i j
  let P := (S.pane i j e).pull S.receiptMap
  by_cases h : ((S.profile i).step j).down
  · have diag : Pass.Diagonal _ _ _ := S.edge_diagonal i j h e
    constructor
    · rw [EPic.pullQ_tmul]
      exact diag.receipt P a
    · rw [← neg_inj, ← n.dual.post_symm, neg_neg, EPic.pullQ_tmul]
      exact diag.receipt_dual P b
  · have diag : Pass.Diagonal _ _ _ := S.edge_diagonal_rev i j h e
    rw [← map_neg, ← S.pane_low_cls i j e, EPic.pullQ_tmul]
    constructor
    · rw [← neg_inj, ← n.post_symm]
      have := diag.receipt P.other b
      rw [P.other_high_cls] at this
      exact this
    · have := diag.receipt_dual P.other a
      rw [P.other_high_cls] at this
      exact this

public lemma panel_bill :
    let d := EPic.pullQ (S.forgetMap le_top) (S.panelPrice ⟨i,j⟩)
    (S.edgePass i j).fee = -d ∧ (S.edgePass i j).dual.fee = -d := by
  dsimp only
  have h (e) := S.panel_post i j e
  unfold Pass.fee
  simp_rw [fun e => (h e).1, fun e => (h e).2, and_self]
  rw [Fintype.sum_eq_single (((S.profile i).step j).factor)]
  · rfl
  · intro e he
    rw [S.pane_high_cls_zero i j he,map_zero,neg_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
