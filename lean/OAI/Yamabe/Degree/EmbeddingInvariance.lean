module

public import OAI.Yamabe.TorusCap.Cigar.KernelElimination
import OAI.Yamabe.TorusCap.Cigar.RowElimination

namespace OAI

set_option autoImplicit false

public section
noncomputable section

open Function Filter
open scoped Topology ContDiff
open Yamabe.Manifolds Yamabe.Gauge Analysis.Hilbert

namespace Yamabe.Degree

variable {G H X Y X' Y' W : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

variable (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y)
    (a' : AffineAction H X') (b' : SmoothRepresentation H Y') (f' : X' → Y')
    (ρ : G →G H) (i : X →ᴬ[ℝ] X') (j : Y →L[ℝ] Y') (r : X' →L[ℝ] W)

variable {a b f a' b' f' ρ i j r}

/-- Embedding comparison of indices, gauge signs, and absolute degrees. -/
theorem EquationEmbedding.result [Hilbertizable (Lie H)] {n m : ℤ}
    (e : EquationEmbedding a b f a' b' f' ρ i j r)
    (hf : FredholmEquation a b f n) (hf' : FredholmEquation a' b' f' m) :
    EquationEmbedding.Result a b f a' b' f' ρ i n m :=
  EquationEmbedding.embedding_invariance e hf hf'

end Yamabe.Degree

namespace Yamabe.TorusCap.Cigar

/-- Elimination of a regular decoupled cap; also local uniqueness 'near'. -/
theorem KernelElimination.result {p : BoundaryAction} {w : BoundarySubgroup p} {c : InteriorProblem p}
    {req : BoundaryTarget w} {row : p.TraceSpace → req.Target} {z : c.Configurations}
    (hz : KernelElimination c req row z) (hc : c.IsEquivariantProblem) (hr : req.Valid row) :
    KernelElimination.LocalDegree c req row z :=
  KernelElimination.elimination_degree hz hc hr

end Yamabe.TorusCap.Cigar

end

end

end OAI
