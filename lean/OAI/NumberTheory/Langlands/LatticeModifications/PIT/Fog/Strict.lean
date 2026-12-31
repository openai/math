module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Light

/-! # Strict increase on depth-killed ratios -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog

open Filter
open scoped Topology

variable {I : Type} [Serre.Available.{0}] (g : Fog I)

theorem seam_cut {X : ∀ i, g.C i} {x} (a : g.fuse.Seam X x) (s : Sb x) :
    ∃ S, a.Cut S s := by
  obtain ⟨S, e⟩ := g.cut_surjective X (a.iso.hom.pull s)
  exact ⟨S, show a.iso.hom.push (g.fuse.cut S) = s from
    e ▸ a.iso.hom_epic.push_pull s⟩

theorem seam_clear (x) (h : g.depth x = 0) :
    ∃ X, Nonempty (g.fuse.Seam X x) ∧ (∀ i, (g.p i).Clear (X i)) :=
  ⟨fun i => (g.p i).incl ((g.p i).skim (g.repr x i)),
    ⟨⟨(g.skim_isIso _ h).iso.symm⟩⟩, fun i => ((g.p i).skim _).2⟩

variable {x y : g.world}

/-- Cost is additive under exact sequences if depth kills the middle term. -/
theorem ν_add (s : Sb x) (h : g.depth x = 0) :
    g.ν x = g.ν s.obj + g.ν s.quot := by
  obtain ⟨X, ⟨a⟩, k⟩ := g.seam_clear x h
  obtain ⟨S, hS⟩ := g.seam_cut a s
  rw [← g.ν_iso a.iso, ← g.ν_iso hS.obj_iso.some, ← g.ν_iso hS.quot_iso.some]
  let A := fun i => (S i).obj
  let B := fun i => (S i).quot
  apply tendsto_nhds_unique (g.tendsto_cost X)
  refine ((g.tendsto_cost A).add (g.tendsto_cost B)).congr fun i => ?_
  rw [← ENNReal.ofReal_add (g.nonneg A i) (g.nonneg B i)]
  dsimp [A,B,cost]
  rw [Film.cost_clear _ (k i), Film.cost_clear _ ((k i).sub (S i).incl_monic),
    Film.cost_clear _ ((k i).quot (S i).proj_epic), (len _).add (S i).short, mul_add, add_div]

theorem eq_top_of_ν (s : Sb x) (d : g.depth x = 0) (h : g.Finite x)
    (e : g.ν x ≤ g.ν s.obj) : s = ⊤ := by
  have eq := le_antisymm e (g.ν_monic s.incl_monic)
  have c := g.ν_add s d
  rw [← eq] at c
  have z : IsZeroA s.quot :=
    (g.ν_eq_zero _).mp (ENNReal.add_right_inj h |>.mp (by rw [add_zero]; exact c.symm))
  rw [← s.ker_proj, z.eq_to s.proj]
  simp

theorem isIso_of_ν {f : Mor x y} (m : f.Monic) (d : g.depth y = 0) (h : g.Finite y)
    (e : g.ν y ≤ g.ν x) : f.IsIso := by
  apply m.isIso
  rw [Mor.epic_iff_range]
  have fm : f.factor.Monic :=
    Mor.Monic.of_seq (g := f.range.incl) (by rwa [f.factor_incl])
  exact g.eq_top_of_ν _ d h (e.trans (g.ν_monic fm))

theorem eq_of_ν {s t : Sb x} (le : s ≤ t) (d : g.depth t.obj = 0) (h : g.Finite t.obj)
    (e : g.ν t.obj ≤ g.ν s.obj) : s = t := by
  have k := (g.isIso_of_ν (Sb.ofLE_monic le) d h e).epic.range_seq t.incl
  simpa using k

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog
