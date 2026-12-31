module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.VisibleFee

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! A slope test: linear window costs leave no shallow kernel. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Pulse Filter
open scoped Topology ENNReal

variable {I : Type} {g : Fog I}

private lemma gap_comp {C : Ac} [Abel C] [Measured C] {X : C} (a b : Mor X X) :
    gap b.ker a.range = gap ⊤ a.range + gap ⊤ b.range - gap ⊤ (a ≫ₐ b).range := by
  have h : gap b.range (a ≫ₐ b).range = gap ⊤ (a.range ⊔ b.ker) := by
    nth_rw 1 [← b.push_top]
    rw [Mor.gap_gc, Mor.range_seq, Mor.pull_push]
  simp only [gap_eq, sup_eq_left.mpr (Mor.range_seq_le a b), top_sup_eq] at *
  rw [sup_comm]
  linarith

lemma worth_comp {i : I} {X : g.C i} (a b : Mor X X) :
    worth g i b.ker a.range =
      worth g i ⊤ a.range + worth g i ⊤ b.range - worth g i ⊤ (a ≫ₐ b).range := by
  unfold worth
  rw [gap_comp]
  ring

lemma cost_worth (g : Fog I) (X : ∀ i, g.C i) (i : I) :
    g.cost X i = worth g i ⊤ ((g.p i).τ.app (X i)).range := by
  let S := ((g.p i).τ.app (X i)).range
  change (g.p i).factor * len _ S.quot / _ = worth g i ⊤ S
  rw [worth, gap_eq, top_sup_eq, Sb.rk_top, Sb.rk_eq, ← (len _).sb_add_quot S, add_sub_cancel_left]

namespace Dial

variable [Serre.Available.{0}] {d : Dial g}

lemma Valid.flat_linear (hd : d.Valid) (X : ∀ i, g.C i) (r : ℝ)
    (h : ∀ t, 0 ≤ t → Tendsto (fun i => worth g i ⊤ ((d.key i t).app (X i)).range)
      g.U.f (𝓝 (t*r))) :
    d.Flat (g.fuse.obj X) := by
  refine ⟨hd, ?_, ?_⟩
  · have hc : Tendsto (g.cost X) g.U.f (𝓝 (d.W*r)) := by
      refine (h d.W hd.pos.le).congr' ?_
      filter_upwards [hd.ae] with i hi
      rw [hi.key_W, cost_worth]
    change g.ν (g.F X) ≠ ⊤
    rw [← g.ofReal_eq_ν X hc]
    exact ENNReal.ofReal_ne_top
  · intro s t
    rcases le_total s 0 with hs|hs
    · rw [d.slab_nonpos hs]; exact le_top
    rcases le_total t 0 with ht|ht
    · rw [d.τ_nonpos ht]
      intro x hx
      rw [Mor.mem_ker, Mor.aid_apply] at hx
      rw [hx]
      exact Sb.zero_mem _
    let S i := ((d.key i s).app (X i)).range
    let T i := ((d.key i t).app (X i)).ker
    have h' : Tendsto (fun i => worth g i (T i) (S i)) g.U.f (𝓝 0) := by
      rw [show (0:ℝ) = s*r + t*r - (s+t)*r by ring]
      refine (((h s hs).add (h t ht)).sub (h _ (add_nonneg hs ht))).congr' ?_
      filter_upwards [hd.ae] with i hi
      rw [hi.add hs ht]
      exact (worth_comp ..).symm
    have hv : d.Visible S := ⟨s,hs, Eventually.of_forall fun _ => le_rfl⟩
    rw [← hd.cut_ker X ht, ← hd.cut_range X hs, ← defect_zero_iff]
    exact tendsto_nhds_unique (hd.worth_limit T hv) (by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h')

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
