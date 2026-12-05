module

public import OAI.Yamabe.TorusCap.Spectrum.BlockDecomposition
public import OAI.Yamabe.Sobolev.BlockMultipliers
public import OAI.Yamabe.NormedInstances.Basic

namespace OAI

/-!
# Decompositions of mode spaces by symmetric block multipliers
-/

namespace Yamabe.TorusCap.Spectrum
public noncomputable section

open Sobolev
open scoped RealInnerProductSpace NormedInstances

set_option maxSynthPendingDepth 8

variable {ι E V : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A presentation as a Sobolev mode space. -/
structure ModeDescription (b : (ι → ℤ) → E →L[ℝ] CoefficientPair V) where
  r : ℝ
  e : E ≃L[ℝ] Modes ι V r
  inner : ∀ x y, ⟪e x, e y⟫ = ⟪x, y⟫
  block : ∀ i x, b i x = Modes.block i (e x)

namespace ModeDescription

variable {b : (ι → ℤ) → E →L[ℝ] CoefficientPair V} (m : ModeDescription b)
include m

lemma inner_eq {x y u v : E}
    (h : ∀ i, ⟪b i x, b i y⟫ = ⟪b i u, b i v⟫) :
    ⟪x, y⟫ = ⟪u, v⟫ := by
  rw [← m.inner, ← m.inner u]
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  apply (Modes.hasSum_inner_block ..).unique
  apply (Modes.hasSum_inner_block ..).congr_fun
  intro i
  simp only [← m.block, h]

lemma decomp [FiniteDimensional ℝ V] {A : (ι → ℤ) → CoefficientPair V →L[ℝ] CoefficientPair V}
    (hsym : ∀ i, (A i).IsSymmetric)
    (hswap : ∀ i v, A (-i) (CoefficientPair.swap v) = CoefficientPair.swap (A i v)) :
    Nonempty (Decomposition b A) := by
  have ok (s) : Modes.symbolOK (fun i => spectralProjection (A i) s) (m.r - m.r) := by
    refine ⟨fun i => spectralProjection_map (hsym i) (hsym _) _ (hswap i) s, 1, ?_⟩
    intro i
    simpa using norm_spectralProjection_le (A i) s
  let P s := m.e.symm.toContinuousLinearMap ∘L
    Modes.mult _ (ok s) ∘L m.e.toContinuousLinearMap
  have blk (s i x) : b i (P s x) = spectralProjection (A i) s (b i x) := by
    simp [m.block, P]
  refine ⟨⟨?_, hsym, P, blk, ?_⟩⟩
  · intro x y h
    exact m.e.injective (Modes.ext_block (by simpa only [← m.block] using h))
  · intro s x y
    exact m.inner_eq fun i => by rw [blk, blk, inner_spectralProjection]

end ModeDescription
end
end Yamabe.TorusCap.Spectrum

end OAI
