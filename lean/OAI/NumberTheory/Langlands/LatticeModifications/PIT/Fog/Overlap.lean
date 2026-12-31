module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World

/-!
# Overlaps in fog

Arrays of cuts on a pair of annual objects, matching via an annual
comparison which is invertible in fog (kernel and cokernel negligible).
The matches survive lattice operations and cost tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog

open Filter
open scoped Ac Topology

variable {I : Type} (g : Fog I) [Serre.Available.{0}]
  {X Y : ∀ i, g.C i}

/-- Matched costs in fog. -/
def IsoCost (X Y : ∀ i, g.C i) :=
  g.ν (g.fuse.obj X) = g.ν (g.fuse.obj Y)

namespace IsoCost

variable {g}

theorem bounded (h : g.IsoCost X Y) (k : ∃ c, ∀ᶠ i in g.U.f, g.cost X i ≤ c) :
    ∃ c, ∀ᶠ i in g.U.f, g.cost Y i ≤ c := by
  erw [← finite_iff, Finite]
  exact fun v => (g.finite_iff X).mpr k (h.trans v)

theorem tendsto {c : ℝ} (h : g.IsoCost X Y) (k : Tendsto (g.cost X) g.U.f (𝓝 c)) :
    Tendsto (g.cost Y) g.U.f (𝓝 c) := by
  have hc : 0 ≤ c := ge_of_tendsto k (.of_forall (g.nonneg X))
  have e := (g.ofReal_eq_ν X k).trans h
  rw [← ENNReal.toReal_ofReal hc, e]
  exact g.tendsto_cost_real Y (fun v => ENNReal.ofReal_ne_top (e.trans v))

theorem upper {c : ℝ} (h : g.IsoCost X Y) (k : ∀ d, c < d → ∀ᶠ i in g.U.f, g.cost X i ≤ d) :
    ∀ d, c < d → ∀ᶠ i in g.U.f, g.cost Y i ≤ d := by
  intro d hd
  have t := g.tendsto_cost_real X ((g.finite_iff X).mpr ⟨_, k d hd⟩)
  obtain ⟨a, ha, ad⟩ := exists_between hd
  exact (h.tendsto t).eventually_le_const ((le_of_tendsto t (k _ ha)).trans_lt ad)

end IsoCost

/-- Arrow inducing an overlap of cylinders in fog. -/
def Overlap (e : ∀ i, Mor (X i) (Y i)) :=
  (g.fuse.map e).IsIso

namespace Overlap

variable {g}
  {X' Y' : ∀ i, g.C i}
  {e : ∀ i, Mor (X i) (Y i)} {e' : ∀ i, Mor (X' i) (Y' i)}

theorem mk
    (h : Tendsto (g.cost (fun i => (e i).ker.obj)) g.U.f (𝓝 0))
    (k : Tendsto (g.cost (fun i => (e i).range.quot)) g.U.f (𝓝 0)) :
    g.Overlap e :=
  ((map_monic_iff ..).mpr h).isIso ((map_epic_iff ..).mpr k)

variable (a : g.Overlap e) (b : g.Overlap e')

def seam : g.fuse.Seam X (g.fuse.obj Y) :=
  ⟨Mor.IsIso.iso a⟩

abbrev Cut (P : ∀ i, Sb (X i)) (p : ∀ i, Sb (Y i)) :=
  a.seam.Cut P (g.fuse.cut p)

abbrev Arrow (F : ∀ i, Mor (X i) (X' i)) (f : ∀ i, Mor (Y i) (Y' i)) :=
  a.seam.Arrow b.seam F (g.fuse.map f)

variable {P Q : ∀ i, Sb (X i)} {p q : ∀ i, Sb (Y i)}
  {F : ∀ i, Mor (X i) (X' i)} {f : ∀ i, Mor (Y i) (Y' i)}

theorem cut_iff :
    a.Cut P p ↔ (g.fuse.map e).push (g.fuse.cut P) = g.fuse.cut p :=
  Iff.rfl

theorem cut_push (P : ∀ i, Sb (X i)) :
    a.Cut P (fun i => (e i).push (P i)) :=
  (g.fuse.cut_push ..).symm

theorem arrow (h : ∀ᶠ i in g.U.f, F i ≫ₐ e' i = e i ≫ₐ f i) :
    a.Arrow b F f := by
  apply Fuse.Seam.arrow_iff.mpr
  change g.fuse.map F ≫ₐ g.fuse.map e' = g.fuse.map e ≫ₐ g.fuse.map f
  rw [← Fuse.map_seq, ← Fuse.map_seq]
  exact g.map_congr h

theorem cut_top : a.Cut (fun _ => ⊤) (fun _ => ⊤) := by
  rw [Cut, Fuse.cut_top]; exact a.seam.top_cut

theorem cut_bot : a.Cut (fun _ => ⊥) (fun _ => ⊥) := by
  rw [Cut, Fuse.cut_bot]; exact a.seam.bot_cut

variable {a b}

theorem Cut.inf (h : a.Cut P p) (k : a.Cut Q q) :
    a.Cut (fun i => P i ⊓ Q i) (fun i => p i ⊓ q i) := by
  rw [Cut, Fuse.cut_inf]
  exact Fuse.Seam.Cut.inf h k

theorem Cut.sup (h : a.Cut P p) (k : a.Cut Q q) :
    a.Cut (fun i => P i ⊔ Q i) (fun i => p i ⊔ q i) := by
  rw [Cut, Fuse.cut_sup]
  exact Fuse.Seam.Cut.sup h k

theorem Arrow.push (h : a.Arrow b F f) (k : a.Cut P p) :
    b.Cut (fun i => (F i).push (P i)) (fun i => (f i).push (p i)) := by
  rw [Cut, Fuse.cut_push]
  exact Fuse.Seam.Arrow.push h k

theorem Arrow.pull (h : a.Arrow b F f) {P : ∀ i, Sb (X' i)} {p : ∀ i, Sb (Y' i)} (k : b.Cut P p) :
    a.Cut (fun i => (F i).pull (P i)) (fun i => (f i).pull (p i)) := by
  rw [Cut, Fuse.cut_pull]
  exact Fuse.Seam.Arrow.pull h k

theorem Cut.defect (h : a.Cut P p) (k : a.Cut Q q) :
    g.IsoCost (fun i => (P i).defect (Q i)) (fun i => (p i).defect (q i)) := by
  rw [IsoCost, ← g.ν_cut_defect p q]
  exact g.ν_iso (h.defect_iso k).some

/-- Matching a common cut implies this defect negligible. -/
theorem Cut.vanish (h : a.Cut P p) (k : a.Cut P q) :
    Tendsto (g.cost fun i => (p i).defect (q i)) g.U.f (𝓝 0) :=
  (g.cut_le ..).mp (h.eq k).le

end Overlap
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog
