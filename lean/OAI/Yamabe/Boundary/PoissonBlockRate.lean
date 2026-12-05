module

public import OAI.Yamabe.Boundary.PoissonRate
public import OAI.Yamabe.Boundary.TraceDef
public import OAI.Yamabe.Sobolev.BlockMultipliers

namespace OAI

/-!
Collar multipliers on ± Hartley blocks.
-/

public section
namespace Yamabe.Boundary

open Sobolev TorusCap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma block_muScale (s t : ℝ) (x : Modes (Fin 3) E s) (k) :
    Modes.block k (muScale s t x) = (mu k ^ (s - t)) • Modes.block k x := by
  apply CoefficientPair.ext <;> simp [coef_muScale]

lemma block_muDrop (m) (x : Trace (m+1) E) (k) :
    Modes.block k (muDrop m x) = mu k • Modes.block k x := by
  apply CoefficientPair.ext <;> simp [coef_muDrop]

lemma block_vhat (i m) (x : Trace m E) (k) :
    Modes.block k (vhat i m x) =
      (freq k (Hexagonal.e i) / mu k) • CoefficientPair.J (Modes.block k x) := by
  apply CoefficientPair.ext <;> simp [coef_vhat, neg_div]

lemma block_bhat (b : Fin 3 → E →L[ℝ] F) (m) (x : Trace m E) (k) :
    Modes.block k (bhat b m x) =
      ∑ i, (freq k (Hexagonal.e i) / mu k) • CoefficientPair.map (b i) (CoefficientPair.J (Modes.block k x)) := by
  simp [bhat_def, Modes.block_map, block_vhat]

end Yamabe.Boundary

end

end OAI
