module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Whole.StableAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stability.Inert
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Schur

/-!
# From whole stability to interval stability
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage

open scoped Ac
open Matrix

variable {M : ModeAlg} {N C : Ac.{0}}
variable [Tensor N] [Abel C] [Tensor C] [Measured C] [TensorMeasured C]

variable [LengthComplete C]
variable [Abel N] [Measured N] {S : Stage M N C} (L : S.Laws) (H : S.Whole)

open Stability
variable {w w' : Ctx Noise} {E F : N}

private def price (L : S.Laws) (E : N) {X : M.Sq w.pos} (hx : M.PSD X) :
    Price (Sb (S.room w E)) where
  R := S.Regular w E
  d := S.d X
  bot := L.regular_bot ..
  top := L.regular_top ..
  inf := L.regular_inf
  sup := L.regular_sup
  semistable h := L.semistable h hx
  origin := by simp [d, L.g_bot]
  total := by simp [d, L.g_top]
  supermod h k := L.supermod h k hx
  usc := L.usc hx

private lemma psdBlocks {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : M.Sq ι} {Y : M.Sq κ} (hx : M.PSD X) (hy : M.PSD Y) :
    M.PSD (fromBlocks X 0 0 Y) := by
  rw [← M.attach_zero_block]
  exact hx.attach_zero hy

include H

private lemma left (E F : N) {X : M.Sq w.pos} (hw : Nonempty w.pos) (hx : M.PSD X) :
    Inert (S.cells w w' E F) (price L E hx) (S.Regular w' F)
      (price (w := w.pair w') L _ (psdBlocks hx M.psd_zero)) where
  top := L.regular_top ..
  rect ha hc := by rw [S.cells_rect]; exact L.regular_rect ha hc
  price {a c} ha hc := by
    rw [S.cells_rect]
    change M.eval (S.g _ _ _) _ = rk c * M.eval (S.g _ _ a) X
    rw [L.g_rect ha hc]
    change M.eval (ι := w.pos ⊕ w'.pos) _ _ = _
    rw [M.eval_fromBlocks_zero]
    simp [M.smul_eval]
  global {J} hJ t {v} hv :=
    H.left w w' E F hw hx J hJ t _
      (fun _ hu => (price L E hx).dom J t hu) v hv

private lemma right (E F : N) {X : M.Sq w'.pos} (hw : Nonempty w'.pos) (hx : M.PSD X) :
    Inert (S.cells w w' E F).swap (price L F hx) (S.Regular w E)
      (price (w := w.pair w') L _ (psdBlocks M.psd_zero hx)) where
  top := L.regular_top ..
  rect hc ha := by rw [IndepPair.swap_rect, S.cells_rect]; exact L.regular_rect ha hc
  price {c a} hc ha := by
    rw [IndepPair.swap_rect, S.cells_rect]
    change M.eval (S.g _ _ _) _ = rk a * M.eval (S.g _ _ c) X
    rw [L.g_rect ha hc]
    change M.eval (ι := w.pos ⊕ w'.pos) _ _ = _
    rw [M.eval_fromBlocks_zero]
    simp [M.smul_eval]
  global {J} hJ t {v} hv :=
    H.right w w' E F hw hx J hJ t _
      (fun _ hu => (price L F hx).dom J t hu) v hv

omit H

private lemma diag_eq {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (Z : M.Sq (ι ⊕ κ))
    (hp : M.PSD Z)
    (hl : Nonempty ι → M.eval Z (fromBlocks 1 0 0 0) = 0)
    (hr : Nonempty κ → M.eval Z (fromBlocks 0 0 0 1) = 0) :
    Z = 0 := by
  have h₁ : M.eval Z (fromBlocks 1 0 0 0) = 0 := by
    rcases isEmpty_or_nonempty ι with h | h
    · rw [show (1 : M.Sq ι) = 0 from Subsingleton.elim ..]; simp
    · exact hl h
  have h₂ : M.eval Z (fromBlocks 0 0 0 1) = 0 := by
    rcases isEmpty_or_nonempty κ with h | h
    · rw [show (1 : M.Sq κ) = 0 from Subsingleton.elim ..]; simp
    · exact hr h
  by_contra hz
  apply (hp.tr_pos hz).ne'
  rw [← M.eval_one]
  have e : (1 : M.Sq (ι ⊕ κ)) = fromBlocks 1 0 0 0 + fromBlocks 0 0 0 1 := by
    ext (i|i) (j|j) : 1 <;> simp [one_apply]
  rw [e, map_add, h₁, h₂, add_zero]

/-- The Whole upper bounds suffice: two sweeps plus interval anchoring
prove the cell pressure formula, and an inclusion-exclusion equality
for matrix degree on stripes. -/
theorem stable_of_whole (L : S.Laws) (H : S.Whole) : S.Stable where
  call_left {w w' E F _ _ _ _} ha hb hc hd h k {X} hw hx J hJ t := by
    intro P
    exact (left (w' := w') L H E F hw hx).call ha hb hc hd h k J hJ t
      (P.cell_le h k) (P.slice h k).left rfl rfl (P.val_left_slice h k)
  call_right {w w' E F _ _ _ _} ha hb hc hd h k {X} hw hx J hJ t := by
    intro P
    refine (right (w := w) L H E F hw hx).call hc hd ha hb k h J hJ t
      (P.cell_le h k) (P.slice h k).right ?_ ?_ ?_
    · rw [IndepPair.swap_rect, IndepPair.swap_rect, sup_comm]
    · exact (P.swap_rect ..).symm
    · intro x
      rw [IndepPair.swap_rect, IndepPair.swap_rect, P.val_right_slice]
  stripe {w w' E F a b c d'} ha hb hc hd h k := by
    classical
    have meet : S.rect a d' ⊓ S.rect b c = S.rect a c := by
      simp only [← S.cells_rect, IndepPair.rect_inf_rect, inf_eq_left.mpr h, inf_eq_right.mpr k]
    have hu := L.regular_rect ha hd
    have hv := L.regular_rect hb hc
    rw [eq_sub_iff_add_eq, ← sub_eq_zero]
    apply diag_eq (ι := w.pos) (κ := w'.pos)
    · apply M.psd_of_eval
      · exact ((L.herm (L.regular_sup hu hv)).add (L.herm (L.regular_rect ha hc))).sub
          ((L.herm hu).add (L.herm hv))
      intro Y hy
      rw [M.sub_eval, M.add_eval, M.add_eval, LinearMap.sub_apply, sub_nonneg,
        LinearMap.add_apply, LinearMap.add_apply, ← meet]
      exact L.supermod hu hv hy
    · intro hw
      rw [M.sub_eval, M.add_eval, M.add_eval, LinearMap.sub_apply, sub_eq_zero,
        LinearMap.add_apply, LinearMap.add_apply]
      simp only [← S.cells_rect]
      exact (left (w' := w') L H E F hw M.psd_one).stripe ha hb hc hd h k
    · intro hw
      rw [M.sub_eval, M.add_eval, M.add_eval, LinearMap.sub_apply, sub_eq_zero,
        LinearMap.add_apply, LinearMap.add_apply]
      have e := (right (w := w) L H E F hw M.psd_one).stripe hc hd ha hb k h
      simp only [IndepPair.swap_rect, S.cells_rect] at e
      rw [sup_comm] at e
      exact e.trans (add_comm ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage
