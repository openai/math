module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Marking
import OAI.Analysis.Langlands.Square.SquareCompare
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Transporting mark comparisons

A shift preserving marked distances per leg allows transporting mixed
tensor norm comparisons up to a constant. This works even though we don't
ask for a map on mark Hilbert spaces. The reason is that projective norm
in a Hilbert space is unchanged by enlarging the Hilbert space.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open Forms HeckeLFunctions TimeGroup

variable {k : Type} [Field k] [Points k]
  {n n' : ℕ} {K L : Kit k} {b : Bunch K.G.Z n} {c : Bunch L.G.Z n'}
  {r : Shift K L b c} {m : Marking K b} {m' : Marking L c}

namespace Shift.IsMarked

open Analysis.Langlands

/-- Mixed vector distances grow at most by the square root of total weight. -/
theorem dist_sq_le (h : r.IsMarked m m') (p : K.Raw b) (v : K.V n) :
    dist (m'.point (r.pullRaw p)) (m'.vector (r.pullV v)) ^ 2 ≤
      K.weight r.z * dist (m.point p) (m.vector v) ^ 2 := by
  rw [r.pullRaw_eq, r.pullV_eq, map_sum, map_sum]
  refine le_trans (pow_le_pow_left₀ dist_nonneg (dist_sum_sum_le ..) 2) ?_
  rw [PiLp.dist_sq_eq_of_L2, Kit.weight]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => (scale_pos _).le)
    (fun _ _ => sq_nonneg _) fun i _ => ?_
  rw [m'.dist_single, Shift.rawLeg_apply, h i _ (p.2 i)]; rfl

/-- Mixed tensor distances grow at most by total weight. -/
theorem dist_tensor_le (h : r.IsMarked m m') (p : K.TRaw b) (t : K.T n) :
    dist (m'.mark (r.pullTRaw p)) (m'.goal (r.pullT t)) ≤
      K.weight r.z * dist (m.mark p) (m.goal t) := by
  rw [dist_eq_norm, dist_eq_norm, Marking.mark, Shift.pullTRaw, Square.mapP_rat_map,
    Marking.goal, Route.pullT, ← ContinuousLinearMap.comp_apply, ← PSquare.map_comp]
  refine Square.compare _ _ _ _ ?_ ?_ _ _
  · exact Finset.sum_nonneg fun _ _ => (scale_pos _).le
  · intro p v
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact h.dist_sq_le p v

end Shift.IsMarked

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
