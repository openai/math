module

public import OAI.Yamabe.AntiSelfDual.Representations
public import OAI.Yamabe.Monopole.SpinForms
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

namespace OAI

/-! The self-dual symbol as projection of a rank-one (in form slots before
antisymmetrization) two-form; abstract consequences of equivariance. -/

set_option autoImplicit false
public noncomputable section
open scoped RealInnerProductSpace
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.AntiSelfDual.OperatorIdentities
open Monopole Manifolds

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- ξ♭ ∧ a. -/
def atom (ξ : E4) (a : Source W) : Alternating E4 W 2 :=
  ContinuousAlternatingMap.alternatizeUncurryFin (flat ξ (Alternating.of1 a))

private theorem of1_apply (a : Source W) (v : Fin 1 → E4) :
    Alternating.of1 a v = a (v 0) := rfl

theorem atom_apply (ξ : E4) (a : Source W) (v : Fin 2 → E4) :
    atom ξ a v = ⟪ξ, v 0⟫ • a (v 1) - ⟪ξ, v 1⟫ • a (v 0) := by
  rw [atom, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [Fin.sum_univ_two, of1_apply, sub_eq_add_neg]

  rfl

local notation "e" => Rn.basis 4

private theorem expand (a : Source W) (v : E4) :
    a v = ∑ i, v i • a (e i) := by
  simp only [← a.map_smul, ← map_sum, Rn.sum_smul_basis]

theorem plus_atom (ξ : E4) (a : Source W) :
    (symbol ξ a).1 = DualityComponents.plus (atom ξ a) := by
  ext k
  rw [symbol_fst, expand]
  fin_cases k <;>
    simp [complexStructure_zero, complexStructure_one, complexStructure_two, Fin.sum_univ_four, DualityComponents.plus_apply, atom_apply] <;>
    abel

/-- Alternating part as sum of exterior atoms. -/
theorem sum_atom (d : E4 →L[ℝ] Source W) (v : Fin 2 → E4) :
    (∑ i, atom (e i) (d (e i))) v =
      d (v 0) (v 1) - d (v 1) (v 0) := by
  simp only [ContinuousAlternatingMap.sum_apply, atom_apply, Finset.sum_sub_distrib, Rn.basis_inner]
  simp only [← smul_apply, ← d.map_smul, ← sum_apply, ← map_sum, Rn.sum_smul_basis]

section

variable (R : E4 ≃L[ℝ] E4) (U : W ≃L[ℝ] W)

theorem div_arrow (ξ : E4) (a : Source W) :
    div (R ξ) (R.arrowCongr U a) = U (div ξ a) := by
  rw [div_apply, div_apply]
  simp

variable (hR : ∀ x y, ⟪R x, R y⟫ = ⟪x, y⟫)
include hR

private theorem inner_eq (ξ v : E4) :
    ⟪R ξ, v⟫ = ⟪ξ, R.symm v⟫ := by
  rw [← hR ξ, R.apply_symm_apply]

theorem atom_arrow (ξ : E4) (a : Source W) :
    atom (R ξ) (R.arrowCongr U a) =
      Alternating.map U.toContinuousLinearMap
        (Alternating.pull R.symm.toContinuousLinearMap (atom ξ a)) := by
  ext v
  change atom (R ξ) (R.arrowCongr U a) v = U (atom ξ a (R.symm ∘ v))
  simp [atom_apply, inner_eq R hR]

private theorem flat_arrow (ξ : E4) (w : W) :
    flat (R ξ) (U w) = R.arrowCongr U (flat ξ w) := by
  ext v
  simp [inner_eq R hR]

theorem grad_arrow (ξ : E4) (w : W) :
    grad (R ξ) (U w) = R.arrowCongr U (grad ξ w) := by
  rw [grad_eq, grad_eq, map_neg, flat_arrow R U hR]

theorem iso_source (g : Gram W) (hU : ∀ w w', g (U w) (U w') = g w w')
    (a a' : Source W) :
    sourceGram g (R.arrowCongr U a) (R.arrowCongr U a') = sourceGram g a a' := by
  have basic (ξ : E4) (w : W) :
      sourceGram g (R.arrowCongr U a) (R.arrowCongr U (flat ξ w)) =
        sourceGram g a (flat ξ w) := by
    rw [← flat_arrow R U hR, sourceGram_flat_right, sourceGram_flat_right]
    simp [hU]
  rw [← sum_flat a', map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => basic _ _

variable (T : Target W ≃L[ℝ] Target W)
variable (heq : ∀ ξ a, symbol (R ξ) (R.arrowCongr U a) = T (symbol ξ a))

private theorem norm_sq_R (ξ : E4) :
    ‖R ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hR, real_inner_self_eq_norm_sq]

include heq

theorem dual_arrow (ξ : E4) (b : Target W) :
    dual (R ξ) (T b) = R.arrowCongr U (dual ξ b) := by
  obtain rfl | h := eq_or_ne ξ 0
  · simp
  obtain ⟨a, rfl⟩ := symbol_surjective h b
  rw [← heq, dual_symbol, norm_sq_R R hR, dual_symbol, map_neg, map_smul]

theorem iso_target (g : Gram W) (hU : ∀ w w', g (U w) (U w') = g w w')
    (b b' : Target W) :
    targetGram g (T b) (T b') = targetGram g b b' := by
  obtain ⟨ξ,h⟩ := exists_ne (0 : E4)
  obtain ⟨a,rfl⟩ := symbol_surjective h b
  obtain ⟨a',rfl⟩ := symbol_surjective h b'
  rw [← heq, ← heq, conformal_symbol, conformal_symbol, norm_sq_R R hR, iso_source R U hR g hU]

end

variable {K : Type} [Group K] [TopologicalSpace K] [Space K]
variable (r : K →G SO4) (ρ : K →G (W ≃L[ℝ] W))

theorem orth (k : K) (x y : E4) :
    ⟪(SO4.gl.comp r) k x, (SO4.gl.comp r) k y⟫ = ⟪x,y⟫ :=
  (SO4.val (r k)).inner_map_map ..

theorem symbol_equiv (k : K) (ξ : E4) (a : Source W) :
    symbol ((SO4.gl.comp r) k ξ) (sourceRepresentation r ρ k a) = targetRepresentation r ρ k (symbol ξ a) := by
  apply Prod.ext
  · let R := (SO4.gl.comp r) k
    let U := ρ k
    change (symbol (R ξ) (R.arrowCongr U a)).1 =
      DualityComponents.rotMap (r k, U) (symbol ξ a).1
    rw [plus_atom, plus_atom, atom_arrow R U (orth r k)]
    exact DualityComponents.plus_rotMap (r k, U) (atom ξ a)
  · change (symbol ((SO4.gl.comp r) k ξ) (sourceRepresentation r ρ k a)).2 = ρ k (symbol ξ a).2
    rw [symbol_snd, symbol_snd]
    suffices div ((SO4.gl.comp r) k ξ) (sourceRepresentation r ρ k a) = ρ k (div ξ a) by
      simpa only [div_apply] using this
    exact div_arrow ((SO4.gl.comp r) k) (ρ k) ξ a

end Yamabe.AntiSelfDual.OperatorIdentities

end

end OAI
