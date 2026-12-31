module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Price
import OAI.NumberTheory.Langlands.ZeroCycle

/-!
# Residual jump prices

`bill`: `tag:jump` (jump determinant sum) for our W.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pola

set_option autoImplicit false

open Wall AG

variable {R : Roster} (S : Shape R) (i : R.I)
local notation "K" => EPicR (S.gd 1)

variable (j : (S.profile i).Panel)

def high : K :=
  EPicR.cls (S.pane i j ((S.profile i).step j).factor).high.line

def low : K :=
  EPicR.cls (S.pane i j ((S.profile i).step j).factor).low.line

/-- One jump determinant class computed directly on changed columns,
negative for a contraction. For dual columns **both** signs switch
(dual determinant, reverse direction), so same expression. -/
def toll : K :=
  if ((S.profile i).step j).down then -high S i j else low S i j

/-- Each scalar layer is free, anywhere. -/
lemma scalar :
    (∀ v e, EPicR.cls (S.vertexCoin i v e).line = 0) ∧
    (∀ j e,
      EPicR.cls (S.pane i j e).src.line = 0 ∧
      EPicR.cls (S.pane i j e).dst.line = 0) := by
  refine ⟨S.vertexCoin_clsR_zero i, fun j e => ⟨S.pane_src_clsR_zero i j e, ?_⟩⟩
  rw [EPicR.cls, GD.Pane.cls_dst_eq_src]
  exact S.pane_src_clsR_zero ..

private lemma low_eq : low S i j = -high S i j := S.pane_low_clsR ..

/-- Can combine a simultaneous opposite scalar step, i.e. charge
the complementary columns instead (moving factor). -/
lemma complement : toll S i j = if ((S.profile i).step j).down then low S i j else -high S i j := by
  simp [toll, low_eq]

/-- The compressed clock coordinate: sum on a leg, difference on an auxiliary. -/
def merge {n : ℕ} {E : Type} (q : Profile n E)
    (x y : q.Panel → ℝ) : q.Panel → ℝ :=
  Sum.elim (fun j => x (.inl j) + y (.inl j)) (fun j => y (.inr j) - x (.inr j))

/--
`slotPrice` is the bill using the individual determinant jumps.

Amounts x, y on early, late respectively. A leg changes two summands
(standard and dual, ordered to expand before contracting); an auxiliary
makes one change (dual) then reverses it. Ignore all scalar jumps (`scalar`).
-/
lemma bill (x y : (S.profile i).Panel → ℝ) :
    S.slotPrice i (merge (S.profile i) x y) =
    (∑ j, (x (.inl j) • toll S i (.inl j) + y (.inl j) • toll S i (.inl j))) +
    (∑ j, (x (.inr j) • toll S i (.inr j) + y (.inr j) • (-toll S i (.inr j)))) := by
  rw [S.slotPrice_eq, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (x (.inl j) + y (.inl j)) • (-high S i (.inl j)) = _
    simp only [toll, low_eq, ite_self, add_smul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (y (.inr j) - x (.inr j)) • high S i (.inr j) = _
    simp only [toll, low_eq, add_smul, sub_eq_neg_add, ite_self, neg_smul, smul_neg, neg_neg]

end OAI.NumberTheory.Langlands.LatticeModifications.Pola
