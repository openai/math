module

public import OAI.Yamabe.Manifolds.Alternating.Forms
import Mathlib.Tactic.FinCases

namespace OAI

public section
namespace Yamabe.Uhlenbeck.Estimates.DiracClosure
open Manifolds

/-- Expand both arguments of a two-form by linear combinations of a common frame. -/
theorem alt_expand {E V ι : Type} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : Alternating E V 2) {a b : ι → ℝ} {e : ι → E}
    {x y : E} (hx : x = ∑ i, a i • e i) (hy : y = ∑ i, b i • e i) :
    ω ![x,y] = ∑ i, ∑ j, a i • b j • ω ![e i, e j] := by
  let B : E →L[ℝ] E →L[ℝ] V :=
    Alternating.equiv1.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp ω.curryLeft
  have heq (v w : E) : ω ![v,w] = B v w := by
    change ω ![v,w] = ω (Fin.cons v (fun _ => w))
    congr 1
    funext k
    fin_cases k <;> rfl
  subst x y
  simp only [heq]
  rw [map_sum B, sum_apply]
  simp only [map_smul B, smul_apply]
  simp only [map_smul, map_sum, Finset.smul_sum]

end Yamabe.Uhlenbeck.Estimates.DiracClosure

end

end OAI
