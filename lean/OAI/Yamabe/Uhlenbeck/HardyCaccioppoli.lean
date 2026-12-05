module

public import OAI.Yamabe.Uhlenbeck.LpDefs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import OAI.Yamabe.Uhlenbeck.HardyEstimate

namespace OAI

/-! # Scalar Caccioppoli -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace Yamabe.Uhlenbeck.Estimates

open Hardy

/-- Scalar Caccioppoli estimate for a divergence inequality in variable
directions, valid also on a punctured ball. -/
public theorem caccioppoli {I : Type*}
    {l : Filter I} {punc : Bool} {r : ℝ}
    {h H : I → E4 → ℝ}
    {P : I → Fin 4 → E4 → ℝ} {e : I → Fin 4 → E4 → E4}
    (hH : InteriorLpBound l punc r 1 H)
    (hP : ∀ᶠ i in l, ∀ j, ContDiffOn ℝ 1 (P i j) (region punc r))
    (he : ∀ᶠ i in l, ∀ j, ContDiffOn ℝ 1 (e i j) (region punc r))
    (he0 : ∀ j, InteriorLpBound l punc r ∞ (fun i => e i j))
    (he1 : ∀ j, InteriorLpBound l punc r ∞ (fun i => fderiv ℝ (e i j)))
    (hb : ∀ s, 0 < s → s < r → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in l, ∀ x ∈ region punc s,
        (∀ j, |P i j x| ≤ C * h i x) ∧
        h i x ^ 2 ≤ (∑ j, fderiv ℝ (P i j) x (e i j x)) + C * (1 + h i x + H i x)) :
    InteriorLpBound l punc r 2 h := by
  have hsq := caccioppoli_sq sob_actual hH hP he he0 he1 hb
  intro s hs hsr
  refine ulp_of_sq (p := 1) ?_ (one_mul _)
  simpa only [Real.norm_eq_abs, sq_abs] using hsq s hs hsr

end Yamabe.Uhlenbeck.Estimates

end
end OAI
