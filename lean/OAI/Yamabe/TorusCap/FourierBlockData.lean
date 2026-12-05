module
public import OAI.Yamabe.TorusCap.FourierBase
public import OAI.Yamabe.Sobolev.BlockMultipliers
public import OAI.Yamabe.Boundary.TorusFrequencies

namespace OAI

/-! On a pair of Hartley coefficients at frequencies `k` and `-k`,
directional derivative has symbol `freq k direction` times the
quarter-turn `CoefficientPair.J`. We work on the whole pair space even at
`k = 0`, where actual coefficients lie on the diagonal.

Symbols are finite-dimensional and have no rate normalization here.
-/

@[expose] public noncomputable section
namespace Yamabe.TorusCap

open Yamabe Monopole Sobolev OAI.Yamabe.Boundary
open ContinuousLinearMap (compL)
set_option maxSynthPendingDepth 8

def TangentialTrace.block (k : Fin 3 → ℤ) : TangentialTrace →L[ℝ] CoefficientPair TangentialFiber :=
  Modes.block k ∘L TangentialTrace.coeTrace.toContinuousLinearMap

section
variable (t : TorusAngles) (k : Fin 3 → ℤ)

def nablaBlock (i : Fin 3) : CoefficientPair TangentialFiber →L[ℝ] CoefficientPair TangentialFiber :=
  freq k (Hexagonal.e i) • CoefficientPair.J + CoefficientPair.map (TangentialFiber.adjoint ((flatReference t).connection i))

/-- Physical boundary Hessian at the reference on one frequency pair. -/
def hessianBlock : CoefficientPair TangentialFiber →L[ℝ] CoefficientPair TangentialFiber :=
  ∑ i, CoefficientPair.map (TangentialFiber.sym i) ∘L nablaBlock t k i

def divBlock : CoefficientPair TangentialFiber →L[ℝ] CoefficientPair GaugeAlgebra :=
  ∑ i, CoefficientPair.map (TangentialFiber.connectionComponent i) ∘L nablaBlock t k i

def gradBlock : CoefficientPair GaugeAlgebra →L[ℝ] CoefficientPair TangentialFiber :=
  ∑ i, CoefficientPair.map (TangentialFiber.vec i) ∘L
    (freq k (Hexagonal.e i) • CoefficientPair.J + CoefficientPair.map (GaugeAlgebra.bracket ((flatReference t).connection i)))

namespace BoundaryFiber

def nablaBlock (i : Fin 3) : CoefficientPair BoundaryFiber →L[ℝ] CoefficientPair BoundaryFiber :=
  freq k (Hexagonal.e i) • CoefficientPair.J + CoefficientPair.map (ad ((flatReference t).connection i))

/-- Augmented boundary Hessian on one frequency pair. -/
def hessianBlock : CoefficientPair BoundaryFiber →L[ℝ] CoefficientPair BoundaryFiber :=
  ∑ i, CoefficientPair.map (sym i) ∘L nablaBlock t k i

end BoundaryFiber
end

/-- Zeroth-order shift in the physical Hessian as the reference moves. -/
def tangentialPotential : TorusAngles →L[ℝ] TangentialFiber →L[ℝ] TangentialFiber :=
  ∑ i, compL ℝ TangentialFiber TangentialFiber TangentialFiber (TangentialFiber.sym i) ∘L TangentialFiber.adjoint ∘L TangentialFiber.connectionComponent i ∘L flatReference

namespace BoundaryFiber

def potential : TorusAngles →L[ℝ] BoundaryFiber →L[ℝ] BoundaryFiber :=
  ∑ i, compL ℝ BoundaryFiber BoundaryFiber BoundaryFiber (sym i) ∘L ad ∘L TangentialFiber.connectionComponent i ∘L flatReference

end BoundaryFiber

/-! ## Normal and tangential parts on coefficient pairs -/

namespace BoundaryFiber

open scoped RealInnerProductSpace

lemma pair_split (x : CoefficientPair BoundaryFiber) :
    CoefficientPair.map ofNormal (CoefficientPair.map normalL x) + CoefficientPair.map ofTan (CoefficientPair.map tanL x) = x := by
  apply CoefficientPair.ext <;> simp [split]

lemma pair_ext {x y : CoefficientPair BoundaryFiber}
    (hn : CoefficientPair.map normalL x = CoefficientPair.map normalL y)
    (ht : CoefficientPair.map tanL x = CoefficientPair.map tanL y) : x = y := by
  rw [← pair_split x, hn, ht, pair_split]

@[simp] lemma pair_normal_ofNormal (x) : CoefficientPair.map normalL (CoefficientPair.map ofNormal x) = x := by
  apply CoefficientPair.ext <;> simp

@[simp] lemma pair_normal_ofTan (x) : CoefficientPair.map normalL (CoefficientPair.map ofTan x) = 0 := by
  apply CoefficientPair.ext <;> simp

@[simp] lemma pair_tan_ofNormal (x) : CoefficientPair.map tanL (CoefficientPair.map ofNormal x) = 0 := by
  apply CoefficientPair.ext <;> simp

@[simp] lemma pair_tan_ofTan (x) : CoefficientPair.map tanL (CoefficientPair.map ofTan x) = x := by
  apply CoefficientPair.ext <;> simp

@[simp] lemma pair_normal_reflect (x) :
    CoefficientPair.map normalL (CoefficientPair.map reflect x) = -CoefficientPair.map normalL x := by
  apply CoefficientPair.ext <;> simp

@[simp] lemma pair_tan_reflect (x) : CoefficientPair.map tanL (CoefficientPair.map reflect x) = CoefficientPair.map tanL x := by
  apply CoefficientPair.ext <;> simp

@[simp] lemma pair_reflect_ofTan (x) : CoefficientPair.map reflect (CoefficientPair.map ofTan x) = CoefficientPair.map ofTan x :=
  pair_ext (by simp) (by simp)

@[simp] lemma pair_reflect_ofNormal (x) :
    CoefficientPair.map reflect (CoefficientPair.map ofNormal x) = -CoefficientPair.map ofNormal x :=
  pair_ext (by simp) (by simp)

@[simp] lemma pair_reflect_reflect (x) : CoefficientPair.map reflect (CoefficientPair.map reflect x) = x :=
  pair_ext (by simp) (by simp)

lemma pair_inner_def (x y : CoefficientPair BoundaryFiber) :
    ⟪x, y⟫ = ⟪CoefficientPair.map normalL x, CoefficientPair.map normalL y⟫ +
      ⟪CoefficientPair.map tanL x, CoefficientPair.map tanL y⟫ := by
  simp [inner_def]
  exact add_add_add_comm ..

lemma pair_norm_sq_eq (x : CoefficientPair BoundaryFiber) :
    ‖x‖ ^ 2 = ‖CoefficientPair.map normalL x‖ ^ 2 + ‖CoefficientPair.map tanL x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using pair_inner_def x x

lemma inner_pair_ofNormal_left (x) (y : CoefficientPair BoundaryFiber) :
    ⟪CoefficientPair.map ofNormal x, y⟫ = ⟪x, CoefficientPair.map normalL y⟫ := by simp

lemma inner_pair_ofNormal_right (x : CoefficientPair BoundaryFiber) (y) :
    ⟪x, CoefficientPair.map ofNormal y⟫ = ⟪CoefficientPair.map normalL x, y⟫ := by simp

@[simp] lemma norm_pair_ofNormal (x) : ‖CoefficientPair.map ofNormal x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [pair_norm_sq_eq]

lemma inner_pair_ofTan_left (x) (y : CoefficientPair BoundaryFiber) :
    ⟪CoefficientPair.map ofTan x, y⟫ = ⟪x, CoefficientPair.map tanL y⟫ := by simp

lemma inner_pair_ofTan_right (x : CoefficientPair BoundaryFiber) (y) :
    ⟪x, CoefficientPair.map ofTan y⟫ = ⟪CoefficientPair.map tanL x, y⟫ := by simp

@[simp] lemma norm_pair_ofTan (x) : ‖CoefficientPair.map ofTan x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [pair_norm_sq_eq]

lemma norm_pair_normal_le (x : CoefficientPair BoundaryFiber) :
    ‖CoefficientPair.map normalL x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pair_norm_sq_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma norm_pair_tan_le (x : CoefficientPair BoundaryFiber) : ‖CoefficientPair.map tanL x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pair_norm_sq_eq]
  exact le_add_of_nonneg_left (sq_nonneg _)

end BoundaryFiber

end Yamabe.TorusCap

end

end OAI
