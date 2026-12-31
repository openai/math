module

public import OAI.NumberTheory.Langlands.OCRealization
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Generic rank of ordinary matrices (interface)

Paper 1 Definition `amb:ordinary`, generic rank equality in
normalization spelled out with `Matrix.rank`.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


class RankAPI : Prop where
  rank_map {s : Scale} {B : Base} (r : Realization s B)
      (A C : Wire s) {F : LField} {M : Mat A.space C.space F} (h : M.Admissible) :
    Tendsto (fun i ↦ ((M i).rank : ℝ) / (s.K i : ℝ) ^ A.space.grade)
      s.U (𝓝 (B.R.rank (r.map A C M).range.obj))

namespace Realization
export RankAPI (rank_map)
end Realization

end OAI.NumberTheory.Langlands.OC
