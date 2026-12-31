module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import OAI.Analysis.Langlands.PSquare
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Pair

/-!
# Leg spaces and tensors

Paper 3 §10. We use `PiLp` for the real (or complex) space being copied
on each leg, and form the symmetric projective tensor square over ℝ.
Multiplication normalization: no factor of two on cross terms.

See also `Tens.Decomp` (decomposition into single-leg and cross summands).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Analysis.Langlands

open scoped PTensor

/-- Leg space. -/
abbrev Legs (n : ℕ) (E : Type*) := PiLp 2 (fun _ : Fin n => E)

/-- Real symmetric projective tensor square of the leg space. -/
abbrev Tens (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  PSquare ℝ (Legs n E)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

namespace Legs

variable (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E]

/-- Insertion in one leg, as a linear isometry. -/
def isingle (i : Fin n) : E →ₗᵢ[𝕜] Legs n E where
  toFun x := PiLp.single 2 i x
  map_add' _ _ := PiLp.single_add ..
  map_smul' c x := by ext k; simp [PiLp.single_apply, smul_ite]
  norm_map' _ := PiLp.norm_single ..

/-- Insertion in one leg. -/
def single (i : Fin n) : E →L[𝕜] Legs n E := (isingle 𝕜 i).toContinuousLinearMap

lemma single_apply (i : Fin n) (x : E) (k : Fin n) :
    single 𝕜 i x k = if k = i then x else 0 :=
  PiLp.single_apply ..

@[simp] lemma norm_single (i : Fin n) (x : E) : ‖single 𝕜 i x‖ = ‖x‖ :=
  (isingle 𝕜 i).norm_map x

/-- Projection onto one leg. -/
def proj (i : Fin n) : Legs n E →L[𝕜] E := PiLp.proj 2 (fun _ => E) i

@[simp] lemma proj_apply (i : Fin n) (x : Legs n E) : proj 𝕜 i x = x i := rfl

lemma sum_single (x : Legs n E) : ∑ i, single 𝕜 i (x i) = x := by
  ext i
  rw [← proj_apply 𝕜, map_sum]
  simp [single_apply]

end Legs

namespace Tens

variable [NormedSpace ℝ E]

/-- Restriction to one leg. -/
def proj (i : Fin n) : Tens n E →L[ℝ] PSquare ℝ E :=
  PSquare.map (Legs.proj ℝ i)

/-- Inclusion on one leg. -/
def single (i : Fin n) : PSquare ℝ E →L[ℝ] Tens n E :=
  PSquare.map (Legs.single ℝ i)

/-- Ordered cross summand. -/
def cross (i j : Fin n) : Tens n E →L[ℝ] E ⊗π[ℝ] E :=
  (2 : ℝ) • (PTensor.map (Legs.proj ℝ i) (Legs.proj ℝ j) ∘L PSquare.incl)

/-- Inclusion of ordered cross summand (when `i ≠ j`). -/
def pair (i j : Fin n) : E ⊗π[ℝ] E →L[ℝ] Tens n E :=
  PSquare.symm ∘L PTensor.map (Legs.single ℝ i) (Legs.single ℝ j)

lemma proj_mul (i : Fin n) (x y : Legs n E) :
    proj i (PSquare.mul ℝ x y) = PSquare.mul ℝ (x i) (y i) :=
  PSquare.map_mul ..

lemma single_mul (i : Fin n) (x y : E) :
    single i (PSquare.mul ℝ x y) = PSquare.mul ℝ (Legs.single ℝ i x) (Legs.single ℝ i y) :=
  PSquare.map_mul ..

lemma cross_mul (i j : Fin n) (x y : Legs n E) :
    cross i j (PSquare.mul ℝ x y) = x i ⊗πₜ[ℝ] y j + y i ⊗πₜ[ℝ] x j := by
  rw [cross, smul_apply, ContinuousLinearMap.comp_apply, PSquare.incl_mul, map_smul,
    smul_inv_smul₀ two_ne_zero, map_add, PTensor.map_tmul, PTensor.map_tmul]
  rfl

lemma pair_tmul (i j : Fin n) (x y : E) :
    pair i j (x ⊗πₜ[ℝ] y) = PSquare.mul ℝ (Legs.single ℝ i x) (Legs.single ℝ j y) := by
  rw [pair, ContinuousLinearMap.comp_apply, PTensor.map_tmul, PSquare.symm_tmul]

end Tens

end OAI.NumberTheory.Langlands.HeckeLFunctions
