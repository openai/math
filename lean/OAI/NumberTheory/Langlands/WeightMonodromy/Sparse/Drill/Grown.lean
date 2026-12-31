module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill.Detect

import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Growing square on the board

Transport across the base read isomorphism.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill

open Restr Incidence

variable (d : Drill)

@[expose] def masses (g) := (d.low g).lowMass d.H
@[expose] def heights := d.high.highMass d.H
@[expose] def flows (g) := d.R.overlapWeight (d.low g) d.high

structure Grown (g) (E : (d.low g).Vert → d.high.Vert → Sb d.X) : Prop
    extends Square d.ℓ.sb (d.V g) (d.masses g) d.U d.heights E (d.flows g) d.error where
  stage_max {s} : s ∈ Set.Icc (0 : ℝ) 1 →
    d.ℓ.sb (Finset.univ.sup (d.growing s)) ≤ s * d.H + d.error
  stage_min {s} : s ∈ Set.Icc (0 : ℝ) 1 →
    s * d.H - d.error ≤ d.ℓ.sb (Finset.univ.sup fun j =>
      Finset.univ.sup fun i => E i j ⊓ d.growing s j)

namespace Valid

variable {d} (hd : d.Valid)
include hd

private theorem read_balanced {ι : Type} [Fintype ι]
    {A : ι → Sb d.Y} {m} {ε} (h : Balanced d.ℓ.sb A m ε) :
    Balanced d.ℓ.sb (fun i => d.read.pull (A i)) m ε where
  nonneg := h.nonneg
  total := by
    rw [← d.read.pull_top, hd.read_pull_sb]
    exact h.total
  error s := by
    rw [← hd.read_pull_sup, hd.read_pull_sb]
    exact h.error s

theorem grown (g) : ∃ E, d.Grown g E := by
  obtain ⟨E, h, hh⟩ := hd.growingSquare g
  have hv : d.R.vol = d.H := scale_vol ..
  rw [hv] at h hh
  refine ⟨fun i j => d.read.pull (E i j), ⟨?_, ?_, ?_⟩⟩
  · exact ⟨hd.read_balanced h.left, hd.read_balanced h.right, hd.read_balanced h.edges,
      fun i j => (hd.read_pull_sb (E i j)).trans_le (h.capped i j),
      fun i j => d.read.pull_mono (h.le_left i j),
      fun i j => d.read.pull_mono (h.le_right i j)⟩
  · intro s hs
    unfold growing
    rw [← hd.read_pull_sup, hd.read_pull_sb]
    exact (hh s hs).1
  · intro s hs
    apply le_trans (hh s hs).2
    apply le_of_eq
    rw [← hd.read_pull_sb]
    simp only [hd.read_pull_sup, Mor.pull_inf]
    rfl

end Valid

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill
