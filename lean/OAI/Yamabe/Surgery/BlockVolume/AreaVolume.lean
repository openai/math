module
public import OAI.Yamabe.Surgery.BlockPointAreaProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
import OAI.Yamabe.Manifolds.Alternating.LowDegree
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.LinearCombination
import OAI.Yamabe.Surgery.AreaPairing.AreaPair

namespace OAI

/-!
# Volume algebra

In general, half-square commutes with pullback. Applied to a direct sum of
two area forms it gives product volume in dimension four. Even without
dimension assumptions we have the mixed-frame evaluation, giving nonvanishing
if neither input vanishes.
-/

namespace Yamabe.Surgery

open Manifolds
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open AreaPairing

private theorem square (a : Alternating E ℝ 2) (v : Fin 4 → E) :
    areaVolume a v =
      a ![v 0, v 1] * a ![v 2, v 3] - a ![v 0, v 2] * a ![v 1, v 3] +
      a ![v 0, v 3] * a ![v 1, v 2] := by
  rw [areaVolume, ContinuousAlternatingMap.smul_apply, Alternating.scalarWedge_two_two]
  simp only [smul_eq_mul]
  ring

private theorem vanish (a : Alternating E ℝ 4) (h : Module.finrank ℝ E = 2) (v : Fin 4 → E) :
    a v = 0 := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos (by omega)
  apply a.toAlternatingMap.map_linearDependent
  intro hlin
  simpa [h] using hlin.fintype_card_le_finrank

private theorem witness (a : Alternating E ℝ 2) (ha : a ≠ 0) :
    ∃ x y, a ![x, y] ≠ 0 := by
  by_contra! h
  apply ha
  exact ext_pair h

public theorem areaVolume_pull (a : Alternating E ℝ 2) (L : F →L[ℝ] E) :
    areaVolume (a.pull L) = (areaVolume a).pull L := by
  ext v
  change _ = areaVolume a (fun i => L (v i))
  rw [square, square]
  simp only [pull_pair]

public theorem areaVolume_productArea
    (hE : Module.finrank ℝ E = 2) (hF : Module.finrank ℝ F = 2)
    (a : Alternating E ℝ 2) (b : Alternating F ℝ 2) :
    areaVolume (productArea a b) =
      (a.pull (ContinuousLinearMap.fst ℝ E F)).scalarWedge
        (b.pull (ContinuousLinearMap.snd ℝ E F)) := by
  ext v
  have h₁ := vanish (areaVolume a) hE (fun i => (v i).1)
  have h₂ := vanish (areaVolume b) hF (fun i => (v i).2)
  rw [square] at h₁ h₂
  rw [square, Alternating.scalarWedge_two_two]
  simp only [smul_eq_mul]
  simp only [prod_pair, pull_pair, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  linear_combination h₁ + h₂

public theorem areaVolume_productArea_apply (a : Alternating E ℝ 2) (b : Alternating F ℝ 2)
    (x y : E) (z t : F) :
    areaVolume (productArea a b) ![(x, 0), (y, 0), (0, z), (0, t)] =
      a ![x, y] * b ![z, t] := by
  rw [square]
  have ha (v) : a ![v, 0] = 0 := a.map_coord_zero 1 rfl
  have hb (v) : b ![0, v] = 0 := b.map_coord_zero 0 rfl
  simp [prod_pair, ha, hb]

public theorem areaVolume_productArea_ne_zero {a : Alternating E ℝ 2} {b : Alternating F ℝ 2}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    areaVolume (productArea a b) ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := witness a ha
  obtain ⟨z, t, hzt⟩ := witness b hb
  intro he
  exact mul_ne_zero hxy hzt (by rw [← areaVolume_productArea_apply, he]; rfl)

end Yamabe.Surgery

end OAI
