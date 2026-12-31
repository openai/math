module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Fold
import OAI.NumberTheory.Langlands.AG.Space.PointValues

/-! # Rank-zero wings -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG Space chain Corr.Recipe Op

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (x y : Step n E)

variable {p k x y} {t : Bool}

omit [Finite E] in
lemma width_pos (hy : y.rank = 1) (a : (wing p k x y t).Pt) :
    0 < width x y t := by
  obtain ⟨K, _, _, _, _, b, _⟩ := pointPerfect p (ptMap (inner ..) a)
  by_contra! h
  have r := input_span (y := y) (t := t) ((outer ..).app b)
  rw [Nat.eq_zero_of_le_zero h, span_zero] at r
  have w := outer_param hy (p := p) (k := k) (x := x) (t := t)
  have e := (w.step b).lo.antisymm (by rw [r]; exact w.low b)
  exact one_ne_zero ((w.step b).unique (span_zero.mpr e.symm))

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]

lemma Fold.half_zero (z : Fold p k x y) (h : width x y t = 0) : z.half t = 0 := by
  have a : (z.tower t).α = 0 := detect (z.tower t).outer _ (fun i hi => by omega)
  have b : (z.tower t).emit = 0 := by
    rw [Tower.emit, a, ← thenAsₗ_apply, map_zero, LinearMap.zero_apply, ← postₗ_apply, map_zero]
  erw [Fold.half, b, map_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
