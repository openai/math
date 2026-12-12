module

public import OAI.NumberTheory.Transcendence.Groups.Structure.Jordan
import OAI.NumberTheory.Transcendence.Groups.Structure.SSDiagonal
import Mathlib.Algebra.Ring.Action.ConjAct

/-! Conjugacy invariance of the semisimple part. -/

namespace OAI.NumberTheory.Transcendence.Groups
open Matrix

variable {K n : Type*} [Field K] [PerfectField K] [Fintype n] [DecidableEq n]

public theorem ssPart_conjugate (g h : GL n K) :
    ssPart (g * h * g⁻¹) = g * ssPart h * g⁻¹ := by
  let x := g * h * g⁻¹
  let f : Matrix n n K ≃ₐ[K] Matrix n n K :=
    MulSemiringAction.toAlgEquiv _ _ (ConjAct.toConjAct g)
  apply Units.ext
  refine matrix_additive_jordan_unique (isSS_ssPart x) (isNilpotent_sub_ssPart x)
    (commute_ssPart x).units_val ((isSS_ssPart h).conj g) ?_ ?_
  · change IsNilpotent (f h.val - f (ssPart h).val)
    rw [← map_sub]
    exact (isNilpotent_sub_ssPart h).map f
  · exact (commute_ssPart h).units_val.map f

end OAI.NumberTheory.Transcendence.Groups
