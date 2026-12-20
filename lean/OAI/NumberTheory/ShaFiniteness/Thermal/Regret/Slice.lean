module

public import OAI.NumberTheory.ShaFiniteness.Flags.Levels
public import OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Basic

/-!
## Slicing along the fresh root
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal

namespace Seg
variable {L : Type*} [Lattice L] (I : Seg L)

lemma d_mono {f : L → ℝ} (hf : Monotone f) {J : Seg L} (h : J ≤ I) :
    J.d f ≤ I.d f := sub_le_sub (hf h.2) (hf h.1)

/-- Slice the cut x by I, without projection to I. -/
def slice (x : L) := mk (inf_le_inf_left x I.fst_le_snd)

/-- Its projection. -/
def graded (x : L) := I.left (I.res_mem x)

lemma graded_le (x) : I.graded x ≤ I := I.left_le _

lemma graded_d (x) {f} (h : Submod f) :
    (I.graded x).d f ≤ (I.slice x).d f := by
  have g := h I.fst (x ⊓ I.snd)
  rw [inf_left_comm, inf_eq_left.mpr I.fst_le_snd] at g
  change f (I.fst ⊔ _) - f I.fst ≤ f (x ⊓ I.snd) - f (x ⊓ I.fst)
  linarith

end Seg

namespace Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L} (r : Frame D) (n : ℕ)

def wall (j : D.Edge) := r.gate n (D.wall j)

lemma wall_mono : Monotone (r.wall n) := (r.gate_mono n).comp D.wall_mono

@[simp] lemma wall_zero : r.wall n 0 = ⊥ := by simp [wall]
@[simp] lemma wall_last : r.wall n (Fin.last _) = ⊤ := by simp [wall]

@[simp] lemma h_wall (j) : r.h (r.wall n j) = 0 := r.h_gate ..

def pane (j : D.Slot) : Seg r.Tan := Seg.mk (r.wall_mono n (show j.castSucc < j.succ from Fin.castSucc_lt_succ).le)

lemma pane_snd (j : D.Slot) :
    (r.pane n j).snd = r.strike n none (D.score j) := by
  change r.gate n (D.wall j.succ) = _
  rw [D.wall_succ, strike]

lemma sum_slice (x) (f) :
    ∑ j, ((r.pane n j).slice x).d f = f x - f ⊥ := by
  simpa only [wall_zero, wall_last, inf_top_eq, inf_bot_eq] using! sum_rises (fun j => f (x ⊓ r.wall n j))

variable {c : ℝ}

/-- Average positive excess response. -/
def tails (c z : ℝ) (x : r.Tan) := 𝔼 i, r.tail n (some i) c z x

lemma d_tails (I : Seg r.Tan) (c z) :
    I.d (r.tails n c z) = 𝔼 i, I.d (r.tail n (some i) c z) := (Finset.expect_sub_distrib ..).symm

lemma d_voices (I : Seg r.Tan) (c) :
    I.d (r.voices n c) = 𝔼 i, I.d (r.P n (some i) c) := (Finset.expect_sub_distrib ..).symm

lemma tails_mono (hc : 0 < c) (z) : Monotone (r.tails n c z) :=
  fun _ _ h => avg_le fun _ => r.tail_mono n _ hc z h

lemma tails_anti (hc : 0 < c) {s t : ℝ} (h : s ≤ t) (I : Seg r.Tan) :
    I.d (r.tails n c t) ≤ I.d (r.tails n c s) := by
  rw [d_tails, d_tails]
  exact avg_le fun _ => r.tail_anti n _ hc h I

lemma tails_dominates (hc : 0 < c) (z) (I : Seg r.Tan) :
    I.d (r.voices n c) - z * I.d (r.ν none) ≤ I.d (r.tails n c z) := by
  rw [d_tails, d_voices, ← d_avg, Finset.mul_expect, ← Finset.expect_sub_distrib]
  exact avg_le fun _ => r.tail_dominates n _ hc z I

/-- Cell tail. -/
def ribbon (j : D.Slot) (s : ℝ) :=
  r.E (fun w => if w.1 = j then max (D.X w - s) 0 else 0)

lemma ribbon_cont (j) : Continuous (r.ribbon j) := by
  refine r.E.continuous fun w => ?_
  split
  · exact (continuous_const.sub continuous_id).max continuous_const
  · exact continuous_const

lemma pane_tail (hc : 0 < c) (l) (j : D.Slot) (s) :
    (r.pane n j).d (r.tail n l c s) =
      r.ν l ⊤ * D.law l (fun w => if w.1 = j then max (D.X w - s) 0 else 0) := by
  change r.tail n l c s (r.gate n (D.wall j.succ)) -
    r.tail n l c s (r.gate n (D.wall j.castSucc)) = _
  rw [r.tail_gate n l hc s (D.wall_mem _) (D.reads_wall l _),
    r.tail_gate n l hc s (D.wall_mem _) (D.reads_wall l _),
    ← mul_sub, ← Read.sub]
  congr 1
  refine Read.congr _ fun w => ?_
  rw [← sub_mul, D.stripe_diff, ite_mul, one_mul, zero_mul]

lemma pane_tails (hc : 0 < c) (j : D.Slot) (s) :
    (r.pane n j).d (r.tails n c s) = r.ribbon j s := by
  rw [d_tails, ribbon, E_run]
  exact avg_congr fun _ => r.pane_tail n hc ..

lemma pane_root_tail (hc : 0 < c) (j : D.Slot) :
    (r.pane n j).d (r.tail n none c (D.score j)) = 0 := by
  rw [r.pane_tail n hc, ν_total, one_mul]
  refine (D.law_diag ?_).trans (D.law none).zero
  simp [Input.X]

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
