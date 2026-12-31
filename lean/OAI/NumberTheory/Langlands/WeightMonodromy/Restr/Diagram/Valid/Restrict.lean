module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram
import OAI.NumberTheory.Langlands.Win.WinLaw
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.IndependentLength
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Restricting tests
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {V A G : Type} [Fintype V] [Fintype A]
  {D : Diagram C V A G} {W : World V A G} (h : D.Valid W)
  {x y : A → ℝ} {a b : V → ℝ}

include h

variable (v : V) {r w : ℝ} {J : Band G}

theorem test_shrink (hyx : y ≤ x) (hy : 0 ≤ width y) (hab : a ≤ b)
    (hr : W.hub v x ≤ r) (hw : 0 ≤ w) (hJ : W.Short J) {l} (hla : l ≤ a v) (t : ℝ) :
    D.test v x a r w J l t ≫ₐ D.shrink x a y b = D.test v y b r w J l t := by
  rw [test, Mor.seq_assoc, h.read_shrink v hyx hy hab hla, ← Mor.seq_assoc,
    ← Mor.seg_seq, (h.basic v).emit_shrink hyx hy hr hw hJ, test]

theorem ch_test (hx : 0 ≤ width x) (r w : ℝ) (J : Band G)
    {l t l' t'} (hl : l ≤ l') (ht : t ≤ t') (hla : l' ≤ a v) :
    ((D.loc v).jet r w J).ch l t l' t' ≫ₐ D.test v x a r w J l' t' =
      D.test v x a r w J l t := by
  rw [test, ← Mor.seq_assoc, Mor.seg_nat _ hl ht, Mor.seq_assoc,
    h.ch_read v hx hl ht hla, test]

/-- Moving the lower edge toward the floor does not change the image in the box. -/
theorem test_range_eq (hx : 0 ≤ width x) (r : ℝ) (hw : 0 ≤ w) (hJ : W.Short J)
    {l l'} (hl : l ≤ l') (hla : l' ≤ a v) (t : ℝ) :
    (D.test v x a r w J l t).range = (D.test v x a r w J l' t).range := by
  rw [← h.ch_test v hx r w J hl le_rfl hla, Mor.range_seq,
    (((h.basic v).jet r hw hJ).toExact.epic hl t).range, Mor.push_top]

theorem test_range_mono (hx : 0 ≤ width x) (r w : ℝ) (J : Band G)
    {l t l' t'} (hl : l ≤ l') (ht : t ≤ t') (hla : l' ≤ a v) :
    (D.test v x a r w J l t).range ≤ (D.test v x a r w J l' t').range := by
  rw [← h.ch_test v hx r w J hl ht hla, Mor.range_seq]
  exact Mor.push_le_range ..

theorem test_push (hyx : y ≤ x) (hy : 0 ≤ width y) (hab : a ≤ b)
    (hr : W.hub v x ≤ r) (hw : 0 ≤ w) (hJ : W.Short J) {l} (hla : l ≤ a v) (t : ℝ) :
    (D.shrink x a y b).push (D.test v x a r w J l t).range =
      (D.test v y b r w J (b v) t).range := by
  rw [← Mor.range_seq, h.test_shrink v hyx hy hab hr hw hJ hla]
  exact h.test_range_eq v hy r hw hJ (hla.trans (hab v)) le_rfl t

theorem read_push (hyx : y ≤ x) (hy : 0 ≤ width y) (hab : a ≤ b)
    {l} (hla : l ≤ a v) (t : ℝ) :
    (D.shrink x a y b).push (D.read v x a l t).range =
      (D.read v y b (b v) t).range := by
  rw [← Mor.range_seq, h.read_shrink v hyx hy hab hla, Mor.range_seq,
    ((h.basic v).shrink_epi hyx hy _ _).range, Mor.push_top,
    ← h.ch_read v hy (hla.trans (hab v)) le_rfl le_rfl, Mor.range_seq,
    (((h.basic v).slab hy).toExact.epic (hla.trans (hab v)) t).range, Mor.push_top]

theorem read_range_mono (hx : 0 ≤ width x)
    {l t l' t'} (hl : l ≤ l') (ht : t ≤ t') (hla : l' ≤ a v) :
    (D.read v x a l t).range ≤ (D.read v x a l' t').range := by
  rw [← h.ch_read v hx hl ht hla, Mor.range_seq]
  exact Mor.push_le_range ..

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid

/-!
## Exact interpolation through arbitrary floor ranges

If both boxes have nonnegative degree, the full slab reads for the intervening layers
are independent and injective on every list of subobjects.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {V A G : Type} [Fintype V] [Fintype A]
  {D : Diagram C V A G} {W : World V A G} (h : D.Valid W)
  {x y : A → ℝ} {a b : V → ℝ}

include h

open Finset

theorem len_floor_kernel (hx : 0 ≤ width x) (hab : a ≤ b)
    (ha : 0 ≤ W.degree a) (hb : 0 ≤ W.degree b) :
    (len C).sb (D.shrink x a x b).ker = width x * (W.degree a - W.degree b) := by
  have h1 := (len C).ker_add_rk (D.shrink x a x b)
  rw [(len C).rk_epic (h.shrink_epi le_rfl hx hab), h.len_box hx, h.len_box hx,
    max_eq_left hb, max_eq_left ha] at h1
  linarith

theorem interp_total (hx : 0 ≤ width x) (hab : a ≤ b)
    (ha : 0 ≤ W.degree a) (hb : 0 ≤ W.degree b) :
    (len C).sb (univ.sup fun v => (D.read v x a (a v) (b v)).range) =
      ∑ v, len C ((D.loc v).slab x (a v) (b v)) := by
  rw [← h.floor_kernel hx hab, h.len_floor_kernel hx hab ha hb]
  simp only [World.degree, World.dot, neg_sub_neg, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [((h.basic v).slab hx).len (hab v)]
  ring

theorem interp (hx : 0 ≤ width x) (hab : a ≤ b)
    (ha : 0 ≤ W.degree a) (hb : 0 ≤ W.degree b)
    (S : ∀ v, Sb ((D.loc v).slab x (a v) (b v))) :
    (len C).sb (univ.sup fun v => (D.read v x a (a v) (b v)).push (S v)) =
      ∑ v, (len C).sb (S v) :=
  (len C).sum_length_push _ (h.interp_total hx hab ha hb) S

theorem read_monic (hx : 0 ≤ width x) (hab : a ≤ b)
    (ha : 0 ≤ W.degree a) (hb : 0 ≤ W.degree b) (v : V) :
    (D.read v x a (a v) (b v)).Monic := by
  apply (len_faithful C).monic_of_rk
  exact (len C).sb_eq_of_big_sup
    (fun w => (len C).rk_le_src (D.read w x a (a w) (b w)))
    (h.interp_total hx hab ha hb).ge v

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid
