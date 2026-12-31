module

public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.Cube.Ribbon
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Probe lines have resolved cubes
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG

variable {ι G : Type} [AddCommGroup G] [LinearOrder G]
  {d : ι → ℕ}

omit [LinearOrder G] in
lemma Koszul.level_eq (x : ι → G) (i : ι) (h : G) (s : Fin (d i + 1) → Bool) :
    level d x i h s = x + axis i (Cube.level s • h) := by
  simp [level, Cube.level, weight, ← Finset.sum_filter]

variable [IsOrderedAddMonoid G] {T : DGCat} [Stable T]

/-- Cube in a probe comes equipped with a triangle ribbon. -/
lemma resolved (X : Diag (shape G d) T) (x i) {h : G} (hh : 0 ≤ h) :
    Cube.Resolved (D := T.triCat) (koszul d x i hh ⋙ lines X) :=
  Cube.resolved_of_zero _ _ ((spec G d).under X).exact (kills X x i hh)

end OAI.NumberTheory.Langlands.Probe
