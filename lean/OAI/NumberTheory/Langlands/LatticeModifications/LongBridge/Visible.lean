module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Flat
public import OAI.NumberTheory.Langlands.CubeGap
public import OAI.NumberTheory.Langlands.LengthRanked

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Pass

/-! Visible cuts: literal year thickness without fog. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Pulse Filter
open scoped Topology ENNReal

variable {I : Type} {g : Fog I}

/-- The actual price of a defect at a year. -/
def worth (g : Fog I) (i : I) {X : g.C i} (S T : Sb X) : ℝ :=
  (g.p i).factor * gap S T / g.u i

namespace Dial

/-- Thick, witnessed on representatives. -/
def Visible (d : Dial g) {X : ∀ i, g.C i} (S : ∀ i, Sb (X i)) : Prop :=
  ∃ t ≥ 0, ∀ᶠ i in g.U.f, ((d.key i t).app (X i)).range ≤ S i

variable {d : Dial g} {X : ∀ i, g.C i} {S : ∀ i, Sb (X i)}

lemma Strict.beat (hw : 0 < d.W) {i : I} (h : d.Strict i) (n : ℕ) (x : g.C i) :
    Pulse.beat (g.p i).τ n x = (d.key i (n*d.W)).app x := by
  induction n with
  | zero => rw [Pulse.zero, Nat.cast_zero, zero_mul, h.unit]
  | succ n ih =>
    rw [Pulse.succ, ih, Nat.cast_succ, add_mul, one_mul, add_comm _ d.W,
      h.add hw.le (mul_nonneg (Nat.cast_nonneg _) hw.le), h.key_W]

lemma Valid.range_visible (hd : d.Valid) (h : d.Visible S) :
    ∃ n : ℕ, ∀ᶠ i in g.U.f, (beat (g.p i).τ n (X i)).range ≤ S i := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨n,hn⟩ := hd.exists_mul t
  refine ⟨n,?_⟩
  filter_upwards [h, hd.ae] with i hi strict
  rw [Strict.beat hd.pos strict, ← strict.tick_eq (ht.trans hn)]
  rw [← strict.tick_eq ht] at hi
  let := d.yearTau i
  exact (Pass.slab_mono (X i) hn).trans hi

variable [Serre.Available.{0}]

lemma Valid.cut_range (hd : d.Valid) (X : ∀ i, g.C i) {t} (ht : 0 ≤ t) :
    g.fuse.cut (fun i => ((d.key i t).app (X i)).range) =
      d.slab (g.fuse.obj X) t := by
  rw [g.fuse.cut_range]
  exact congrArg Mor.range (hd.τ_key ht X).symm

lemma Valid.cut_ker (hd : d.Valid) (X : ∀ i, g.C i) {t} (ht : 0 ≤ t) :
    g.fuse.cut (fun i => ((d.key i t).app (X i)).ker) =
      (d.τ t (g.fuse.obj X)).ker := by
  rw [g.fuse.cut_ker]
  exact congrArg Mor.ker (hd.τ_key ht X).symm

lemma Valid.thick (hd : d.Valid) (h : d.Visible S) : d.Thick (g.fuse.cut S) := by
  obtain ⟨t,ht,h⟩ := h
  use t
  rw [← hd.cut_range X ht]
  exact g.cut_mono h

lemma Valid.cut_push (hd : d.Valid) (S : ∀ i, Sb (X i)) {t} (ht : 0 ≤ t) :
    g.fuse.cut (fun i => ((d.key i t).app (X i)).push (S i)) =
      (d.τ t _).push (g.fuse.cut S) := by
  rw [g.fuse.cut_push]
  exact congrArg (Mor.push · _) (hd.τ_key ht X).symm

lemma Valid.cut_pull (hd : d.Valid) (S : ∀ i, Sb (X i)) {t} (ht : 0 ≤ t) :
    g.fuse.cut (fun i => ((d.key i t).app (X i)).pull (S i)) =
      (d.τ t _).pull (g.fuse.cut S) := by
  rw [g.fuse.cut_pull]
  exact congrArg (Mor.pull · _) (hd.τ_key ht X).symm

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
