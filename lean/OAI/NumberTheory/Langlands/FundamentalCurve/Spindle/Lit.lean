module

import OAI.MeasureTheory.Langlands.CastSum
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Batch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll.ScrollCuts
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Grid

/-!
# Grid aligned to a scroll
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]

variable {ι : Type} [Fintype ι] [LinearOrder ι] {X Y : C}
variable {d : Drum S ι X Y}

structure Lit (a : Scroll d) (H : S.Horizons) (x : M.Probe d.s.slot)
    (b : Grid d.s d.g) : Prop where
  lined : a.wrap.Lined
  sound : b.Sound H x

namespace Lit

open MeasureTheory.Langlands

variable {a : Scroll d} {H : S.Horizons} {x : M.Probe d.s.slot} {b : Grid d.s d.g}
variable (l : Lit a H x b)
include l

def batch : Batch a.wrap H x :=
  ⟨fun i => ⟨_,l.sound.here (a.k i)⟩⟩

omit l in
private lemma bill_zero (y : EReal) (r : ℝ) (h : y - r = 0) : y = r := by
  induction y with
  | bot => simp at h
  | top => simp at h
  | coe => rw [← EReal.coe_sub] at h; norm_cast at h; rw [sub_eq_zero.mp h]

lemma cell (i) (u : d.waist (a.k i)) :
    b.d u.val = l.batch.quote i (a.slip i u) := by
  obtain ⟨s,f⟩ := l.sound.cell (a.k i)
  let y (w : d.waist (a.k i)) :=
    b.h (a.k i) (tapCut d.s d.g (a.k i) w.val) - b.h (a.k i) (tapCut d.s d.g (a.k i) ⊥)
  let t := M.eval (a.wrap.slope i) (M.square x)
  have eq (w : d.waist (a.k i)) :
      l.batch.quote i (a.slip i w) = y w - ↑(rk w.val * t) := by
    rw [Batch.quote,a.stamp,a.size,Belt.ranks,mul_comm]
    have bot : tapCut d.s d.g (a.k i) ⊥ = d.s.inc.push (a.F.lo i) := by
      rw [tapCut,RelA.pull_bot,a.lo]
    unfold y
    rw [bot]; rfl
  have e : rk (d.block (a.k i)) * s = rk (d.block (a.k i)) * t := by
    apply EReal.coe_eq_coe_iff.mp
    refine (bill_zero (y ⊤) _ ((f _ le_rfl).symm.trans (l.sound.zero _))).symm.trans (bill_zero _ _ ?_)
    exact (eq ⊤).symm.trans (by rw [map_top,l.batch.quote_top l.lined])
  have cost : rk u.val * s = rk u.val * t := by
    by_cases z : rk (d.block (a.k i)) = 0
    · simp [le_antisymm ((rk_mono u.upper).trans_eq z) (rk_nonneg _)]
    · rw [mul_left_cancel₀ z e]
  rw [f u.val u.upper, cost,eq]

lemma stable {K} (h : d.g.split.Stable K) :
    b.d K = ∑ i, l.batch.quote i (a.read K i) := by
  rw [l.sound.split _ h,← a.k.sum_comp]
  exact Finset.sum_congr rfl fun i _ => l.cell i (d.atCut _ K)

lemma part_zero (s : Set ι) : b.d (d.g.split.part s) = 0 := by
  rw [l.sound.split _ (d.g.split.stable_part _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases e : i ∈ s
  · rw [inf_eq_right.mpr (d.g.split.block_le_part e), l.sound.zero]
  · have h := d.g.split.disjoint_part (t := {i}) (s := s) (by simpa)
    rw [Split.block,h.eq_bot,b.d.bot]


lemma top_zero : b.d ⊤ = 0 := by simpa using l.part_zero Set.univ

lemma accept {K} (h : d.g.split.Stable K) (f : b.d K ≠ ⊥) :
    l.batch.Accepts (a.read K) := by
  intro i
  apply l.batch.quote_valid
  intro e
  exact f (by rw [l.stable h,← Finset.add_sum_erase _ _ (Finset.mem_univ i),e]; simp)

lemma paid {K} (h : d.g.split.Stable K) (f : l.batch.Accepts (a.read K)) :
    b.d K = ↑(l.batch.tab (a.read K)) := by
  rw [l.stable h,Batch.tab,ereal_sum]
  exact Finset.sum_congr rfl fun i _ => l.batch.quote_reg l.lined (f i)

lemma paid_write {u : a.Tray} (f : l.batch.Accepts u) :
    b.d (a.write u) = ↑(l.batch.tab u) := by
  rw [l.paid (a.stable _),a.back]
  rwa [a.back]

open scoped ENNReal
lemma cap (hf : a.wrap.heat H x ≠ ∞) (K) {t : ℝ} (ht : 0 < t) :
    b.d K ≤ ↑((a.wrap.heat H x).toReal / t + t * len C X) := by
  obtain ⟨f,r,h⟩ := Sift.sort d.g.split
  refine (r.price b.d l.part_zero K).trans ?_
  by_cases e : b.d (f K) = ⊥
  · rw [e]; exact bot_le
  have z := l.accept (h K) e
  rw [l.paid (h K) z]
  exact EReal.coe_le_coe_iff.mpr (l.batch.cap l.lined hf z ht)

end Lit

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
