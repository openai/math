module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Gap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Rect
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeProduct
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeValue

/-!
# Adaptive grafts: geometry and means
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {X Y : C}

structure Splice (l : Sleeve S X) (t : Sheet S Y) where
  m : Fin l.n → ℕ
  right (i : Fin l.n) : FlagChain (Sb Y) (m i)
  n : ℕ
  F : FlagChain (Sb (X ⊗ₒ Y)) n
  e : ((i : Fin l.n) × Fin (m i)) ≃ Fin n
  graft : Graft l.F right e F

namespace Splice

variable {l : Sleeve S X} {t : Sheet S Y} (g : Splice l t)

abbrev branch (i : Fin l.n) : Sleeve S Y := .mk t _ (g.right i)
abbrev trunk : Sleeve S (X ⊗ₒ Y) := .mk (l.s.tensor t) _ g.F

def key (i) (j : Fin (g.branch i).n) : Fin g.trunk.n := g.e ⟨i,j⟩

lemma sum (f : Fin g.trunk.n → ℝ) :
    ∑ k, f k = ∑ i, ∑ j, f (g.key i j) :=
  (g.e.sum_comp _).symm.trans (Fintype.sum_sigma _)

lemma lo (i j) : g.trunk.F.lo (g.key i j) =
    strip (l.F.lo i) (l.F.hi i) ((g.branch i).F.lo j) :=
  (g.graft i j).1.trans (sup_comm ..)
lemma hi (i j) : g.trunk.F.hi (g.key i j) =
    strip (l.F.lo i) (l.F.hi i) ((g.branch i).F.hi j) :=
  (g.graft i j).2.trans (sup_comm ..)

variable [Measured C] [TensorMeasured C]

lemma mass (i j) : g.trunk.F.mass (g.key i j) = l.F.mass i * (g.branch i).F.mass j := by
  rw [FlagChain.mass, hi, lo]; exact sizeStrip (l.F.le i) ..

lemma prob (i j) : g.trunk.prob (g.key i j) = l.prob i * (g.branch i).prob j := by
  rw [Sleeve.prob, mass, len_tObj, ← div_mul_div_comm]
  rfl

variable [LengthComplete C]

structure Valid : Prop where
  left : l.Valid
  right (i) : (g.branch i).Valid

end Splice

variable [Measured C] [LengthComplete C]

lemma Sleeve.Valid.nonempty {l : Sleeve S X} (h : l.Valid) : Nonempty (Fin l.n) := by
  by_contra! he
  simpa using h.sum_prob

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

lemma Sleeve.Valid.board {l : Sleeve S X} (h : l.Valid) : Board l.s :=
  ⟨h.sheet.monic, h.sheet.reg_top Booth.laws⟩

namespace Splice.Valid

variable {l : Sleeve S X} {t : Sheet S Y} {g : Splice l t} (h : g.Valid)
include h

section
omit [Abel N] [Measured N] [Booth S]

lemma pos : 0 < len C (X ⊗ₒ Y) := by
  rw [len_tObj]; exact mul_pos h.left.pos (h.right h.left.nonempty.some).pos

lemma sheet : g.trunk.s.Valid := h.left.sheet.tensor (h.right h.left.nonempty.some).sheet

set_option backward.isDefEq.respectTransparency.types false in
lemma plate (i a b) :
    g.trunk.plate (a,b) = l.plate a * (g.branch i).plate b := by
  rw [Sleeve.plate]
  rw [show g.trunk.s.sector (a,b) = _ from
      h.left.sheet.sectorTensor (h.right i).sheet a b,
    sizeTensor, len_tObj, ← div_mul_div_comm]
  rfl

end

lemma regular (k) : g.trunk.s.reg (g.trunk.F.cut k) := by
  induction k using Fin.cases with
  | zero => rw [FlagChain.cut_zero]; exact bBot _
  | succ k =>
    obtain ⟨⟨i,j⟩,rfl⟩ := g.e.surjective k
    change g.trunk.s.reg (g.trunk.F.hi (g.key i j))
    rw [hi]
    exact bStrip (h.right i).board (h.left.lo _) (h.left.hi _) ((h.right i).hi _)

end Splice.Valid

lemma eval_block {ι κ : Type} [Fintype ι] [Fintype κ] (G : M.Sq ι) (H : M.Sq κ)
    (Z : M.Sq (ι ⊕ κ)) :
    M.eval (Matrix.fromBlocks G 0 0 H) Z =
      M.eval G (Z.submatrix Sum.inl Sum.inl) + M.eval H (Z.submatrix Sum.inr Sum.inr) := by
  rw [M.eval_comm, M.eval_fromBlocks_zero, M.eval_comm G, M.eval_comm H]
  rfl

namespace Splice.Valid
variable {l : Sleeve S X} {t : Sheet S Y} {g : Splice l t} (h : g.Valid)
include h

lemma slope {i j} (hp : g.trunk.F.mass (g.key i j) ≠ 0) (Z : M.Sq (l.s.slot ⊕ t.slot)) :
    M.eval (g.trunk.slope (g.key i j)) Z =
    M.eval (l.slope i) (Z.submatrix Sum.inl Sum.inl) +
      M.eval ((g.branch i).slope j) (Z.submatrix Sum.inr Sum.inr) := by
  apply mul_left_cancel₀ hp
  erw [Sleeve.eval_pay, Sleeve.d, Sleeve.d, ← LinearMap.sub_apply, ← M.sub_eval, hi, lo]
  let k := h.right i
  have e := h.left.board.diffStrip k.board (h.left.lo i) (h.left.hi i)
    (k.lo j) (k.hi j) (l.F.le i) ((g.branch i).F.le j)
  rw [← l.pay, ← (g.branch i).pay] at e
  erw [e, mass, eval_block]
  simp only [M.smul_eval, LinearMap.smul_apply, smul_eq_mul]
  rw [← FlagChain.mass, ← FlagChain.mass]
  ring

lemma mean (i) (Z : M.Sq (l.s.slot ⊕ t.slot)) :
    M.eval g.trunk.mean Z =
    M.eval l.mean (Z.submatrix Sum.inl Sum.inl) +
      M.eval (g.branch i).mean (Z.submatrix Sum.inr Sum.inr) := by
  have a := h.left.board
  have b := (h.right i).board
  have e := a.block b a.top b.top
  simp only [Sb.top_tensor_top, Sb.rk_top] at e
  unfold Sleeve.mean
  erw [e, M.smul_eval, LinearMap.smul_apply, eval_block]
  simp only [M.smul_eval, LinearMap.smul_apply, len_tObj, smul_eq_mul]
  have lp := h.left.pos
  have rp := (h.right i).pos
  field_simp

end Splice.Valid

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
