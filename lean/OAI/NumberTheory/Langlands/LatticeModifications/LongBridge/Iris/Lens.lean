module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Iris
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chamber

/-! Lens through deadlines. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Filter Pane
open scoped ENNReal Topology
variable [Serre.Available.{0}] {I : Type} {g : PIT.Fog I} {d : Dial g}
variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}

namespace Iris
variable {s : Scope μ Ω} (w : Iris s)

variable {X Y Z : g.world}

lemma mono {S T : s.R.T → Sb X} (h : ∀ᶠ t in s.R.U.f, S t ≤ T t) :
    w.cut S ≤ w.cut T := s.lens_mono w.k h

lemma push_cut (f : Mor X Y) (S) :
    (w.map f).push (w.cut S) = w.cut (fun t => f.push (S t)) :=
  ((w.lens g).cut_push _ _).symm

lemma pull_cut (f : Mor X Y) (S) :
    (w.map f).pull (w.cut S) = w.cut (fun t => f.pull (S t)) :=
  ((w.lens g).cut_pull _ _).symm

lemma cut_inf (S T : s.R.T → Sb X) :
    w.cut S ⊓ w.cut T = w.cut (fun t => S t ⊓ T t) :=
  ((w.lens g).cut_inf _ _).symm

lemma map_seq (f : Mor X Y) (v : Mor Y Z) :
    w.map (f ≫ₐ v) = w.map f ≫ₐ w.map v :=
  (w.lens g).map_seq _ _

lemma epic {f : Mor X Y} (e : f.Epic) : (w.map f).Epic := by
  rw [Mor.epic_iff_range, map, ← PIT.Fuse.cut_range, e.range, PIT.Fuse.cut_top]

variable (a : Chamber s d)
abbrev hi := w.cut (a.hi w.j w.k)
abbrev lo := w.cut (a.lo w.j w.k)
abbrev icon := w.map a.cabin.icon

structure Clear : Prop where
  sounds : w.Sounds a.prism
  lit : a.Lit w.c w.j

namespace Clear
variable {w a} (h : w.Clear a)
include h

lemma high : w.leaf a.prism 0 ≤ (w.icon a).pull (w.hi a) := by
  obtain ⟨_,_,e⟩ := h.lit.horn
  rw [icon, hi, pull_cut]
  apply w.mono
  exact e.mono fun t b => (b (w.k t)).high.ge.trans inf_le_left

lemma low : (w.icon a).pull (w.lo a) ⊓ w.main a.prism ≤ w.leaf a.prism d.W := by
  obtain ⟨_,_,e⟩ := h.lit.horn
  rw [icon, lo, pull_cut, main, cut_inf]
  apply w.mono
  exact e.mono fun t b => (b (w.k t)).low.le

lemma split :
    w.hi a ≤ (w.icon a).push (w.leaf a.prism 0) ⊔ w.lo a := by
  apply (w.epic h.lit.iso.epic).pull_le_pull.mp
  rw [Mor.pull_sup_push]
  obtain ⟨H,hH,e⟩ := h.lit.horn
  have up : (w.icon a).pull (w.hi a) ≤ (w.τ d H _).pull (w.leaf a.prism H) := by
    rw [pull_cut, pull_cut]
    exact w.mono (e.mono fun t b => (b (w.k t)).upper)
  have dn : (w.τ d H _).pull (w.leaf a.prism (H+d.W)) ≤ (w.icon a).pull (w.lo a) := by
    rw [pull_cut, pull_cut]
    exact w.mono (e.mono fun t b => (b (w.k t)).lower)
  have c := h.sounds.cover 0 hH h.sounds.flat.valid.pos.le
  rw [zero_add] at c
  refine up.trans (((w.τ d H _).pull_mono c).trans ?_)
  rw [Mor.pull_sup_push]
  exact sup_le_sup_left dn _

end Clear
end Iris
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
