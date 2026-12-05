module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import OAI.Yamabe.Manifolds.Density.Frame
public import OAI.Yamabe.Manifolds.Gram.GramVolume
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

namespace OAI

/-! Algebraic volume identities (pointwise). -/

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

open Density
open scoped Matrix

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n m : ℕ}
  (g : Gram E) (h : Gram F)
  (e : (Fin n → ℝ) →L[ℝ] E) (f : (Fin m → ℝ) →L[ℝ] F)

namespace Gram

lemma gramMatrix_apply (i j) : g.gramMatrix e i j = g (col e i) (col e j) := rfl

lemma gramMatrix_eq :
    g.gramMatrix e = LinearMap.BilinForm.toMatrix' (g.pull e).toBilinForm := by
  ext; rw [LinearMap.BilinForm.toMatrix'_apply]; rfl

lemma gramMatrix_comp (A : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) :
    g.gramMatrix (e.comp A) =
      (LinearMap.toMatrix' A.toLinearMap)ᵀ * g.gramMatrix e * LinearMap.toMatrix' A.toLinearMap := by
  rw [gramMatrix_eq, gramMatrix_eq, ←LinearMap.BilinForm.toMatrix'_comp]
  rfl

lemma dot_gramMatrix (x y) : x ⬝ᵥ (g.gramMatrix e *ᵥ y) = g (e x) (e y) := by
  rw [←Matrix.toBilin'_apply', gramMatrix_eq, Matrix.toBilin'_toMatrix']
  rfl

lemma gramMatrix_pull (p : F →L[ℝ] E) :
    (g.pull p).gramMatrix f = g.gramMatrix (p.comp f) := rfl

lemma density_pull (p : F →L[ℝ] E) :
    (g.pull p).density f = g.density (p.comp f) := rfl

lemma density_nonneg : 0 ≤ g.density e := Real.sqrt_nonneg _

lemma density_comp (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    g.density (e.comp A) = |A.det| * g.density e := by
  rw [density, gramMatrix_comp, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix', mul_right_comm, ←sq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]
  rfl

lemma density_of_orthonormal (he : ∀ i j, g (col e i) (col e j) = if i = j then 1 else 0) :
    g.density e = 1 := by
  have hm : g.gramMatrix e = 1 := Matrix.ext fun i j => by
    rw [gramMatrix_apply, he, Matrix.one_apply]
  rw [density, hm, Matrix.det_one, Real.sqrt_one]

lemma density_castFrame (hc : n = m) : g.density (castFrame hc e) = g.density e := by cases hc; rfl

lemma density_smul (c : ℝ) (hc : 0 ≤ c) :
    (c • g : Gram E).density e = Real.sqrt c ^ n * g.density e := by
  have hm : (c • g : Gram E).gramMatrix e = c • g.gramMatrix e := rfl
  have hp : c ^ n = (Real.sqrt c ^ n) ^ 2 := by rw [pow_right_comm, Real.sq_sqrt hc]
  rw [density, hm, Matrix.det_smul, Fintype.card_fin,
    Real.sqrt_mul (pow_nonneg hc _), hp, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]
  rfl

end Gram

namespace IsGram

variable {g} (hg : IsGram g)
include hg

lemma hermitian_gramMatrix : (g.gramMatrix e).IsHermitian :=
  .ext fun i j => by rw [star_trivial]; exact hg.symm _ _

lemma psd_gramMatrix : (g.gramMatrix e).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hg.hermitian_gramMatrix e, fun x => ?_⟩
  rw [star_trivial, Gram.dot_gramMatrix]
  by_cases hx : e x = 0
  · rw [hx, map_zero]
  exact (hg.pos hx).le

lemma density_sq : g.density e ^ 2 = (g.gramMatrix e).det :=
  Real.sq_sqrt (hg.psd_gramMatrix e).det_nonneg

variable {e}

lemma pd_gramMatrix (he : Injective e) : (g.gramMatrix e).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hg.hermitian_gramMatrix e, fun x hx => ?_⟩
  rw [star_trivial, Gram.dot_gramMatrix]
  exact hg.pos ((map_ne_zero_iff e he).mpr hx)

lemma density_pos (he : Injective e) : 0 < g.density e :=
  Real.sqrt_pos.mpr (hg.pd_gramMatrix he).det_pos

end IsGram

namespace Gram

lemma gramMatrix_cross :
    (g.cross h).gramMatrix (append e f) = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (g.gramMatrix e) 0 0 (h.gramMatrix f)) := by
  have cr (x y) : (g.cross h) x y = g x.1 y.1 + h x.2 y.2 := rfl
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [gramMatrix_apply, col_append_castAdd, col_append_natAdd, cr]

lemma density_cross (hg : IsGram g) :
    (g.cross h).density (append e f) = g.density e * h.density f := by
  rw [density, gramMatrix_cross, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Real.sqrt_mul (hg.psd_gramMatrix e).det_nonneg]
  rfl

variable (g' : Gram E)

lemma relativeDensity_nonneg : 0 ≤ g.relativeDensity g' :=
    div_nonneg (density_nonneg ..) (density_nonneg ..)

lemma relativeDensity_eq {e : (Fin n → ℝ) →L[ℝ] E} (he : Bijective e) :
    g.relativeDensity g' = g.density e / g'.density e := by
  have hn := (frameEquiv e he).symm.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℝ)
  subst n
  let := FiniteDimensional.of_surjective e.toLinearMap he.surjective
  obtain ⟨A,ha,rfl⟩ := factor_det _ (someFrame_bijective rfl) he
  rw [density_comp, density_comp, mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]
  rfl

lemma relativeDensity_pull [FiniteDimensional ℝ F] {p : F →L[ℝ] E} (hp : Bijective p) :
    (g.pull p).relativeDensity (g'.pull p) = g.relativeDensity g' := by
  let s := someFrame F (Module.finrank ℝ F)
  exact (g.relativeDensity_eq g' (e := p.comp s) (hp.comp (someFrame_bijective rfl))).symm

lemma relativeDensity_inv : (g.relativeDensity g')⁻¹ = g'.relativeDensity g := inv_div ..

end Gram

namespace IsGram

variable [FiniteDimensional ℝ E] {g} (hg : IsGram g)
include hg

lemma rel_self : g.relativeDensity g = 1 :=
  div_self (hg.density_pos (someFrame_bijective rfl).injective).ne'

lemma rel_pos {g' : Gram E} (hg' : IsGram g') : 0 < g.relativeDensity g' :=
  div_pos (hg.density_pos (someFrame_bijective rfl).injective)
    (hg'.density_pos (someFrame_bijective rfl).injective)

lemma rel_mul_density (g' : Gram E) (hn : Module.finrank ℝ E = n) :
    g'.relativeDensity g * g.density e = g'.density e := by
  subst n
  obtain ⟨A,rfl⟩ := factor _ (someFrame_bijective rfl) e
  rw [Gram.density_comp, Gram.density_comp, mul_left_comm]
  exact congrArg _ (div_mul_cancel₀ _ (hg.density_pos (someFrame_bijective rfl).injective).ne')

lemma rel_mul (g₁ g₂ : Gram E) :
    g₁.relativeDensity g * g.relativeDensity g₂ = g₁.relativeDensity g₂ := by
  unfold Gram.relativeDensity
  rw [←mul_div_assoc, div_mul_cancel₀ _ (hg.density_pos (someFrame_bijective rfl).injective).ne']

end IsGram

namespace Gram

variable {r : WithTop ℕ∞}

lemma contDiff_gramMatrix_det :
    ContDiff ℝ r (fun p : Gram E × ((Fin n → ℝ) →L[ℝ] E) => (p.1.gramMatrix p.2).det) := by
  simp_rw [Matrix.det_apply', gramMatrix_apply, col]
  fun_prop

lemma continuous_density :
    Continuous (fun p : Gram E × ((Fin n → ℝ) →L[ℝ] E) => p.1.density p.2) :=
  (contDiff_gramMatrix_det (r := 0)).continuous.sqrt

lemma contDiffAt_density (hg : IsGram g) (he : Injective e) :
    ContDiffAt ℝ r (fun p : Gram E × ((Fin n → ℝ) →L[ℝ] E) => p.1.density p.2) (g,e) :=
  contDiff_gramMatrix_det.contDiffAt.sqrt (hg.pd_gramMatrix he).det_pos.ne'

variable [FiniteDimensional ℝ E]

lemma continuousAt_relativeDensity {g' : Gram E} (hg' : IsGram g') :
    ContinuousAt (fun p : Gram E × Gram E => p.1.relativeDensity p.2) (g,g') :=
  (continuous_density.comp (continuous_fst.prodMk continuous_const)).continuousAt.div
    (continuous_density.comp (continuous_snd.prodMk continuous_const)).continuousAt
    (hg'.density_pos (someFrame_bijective rfl).injective).ne'

lemma contDiffAt_relativeDensity {g g' : Gram E} (hg : IsGram g) (hg' : IsGram g') :
    ContDiffAt ℝ r (fun p : Gram E × Gram E => p.1.relativeDensity p.2) (g,g') := by
  have he : Injective (someFrame E (Module.finrank ℝ E)) := (someFrame_bijective rfl).injective
  let s := someFrame E (Module.finrank ℝ E)
  exact ((contDiffAt_density _ _ hg he).comp (g,g') (f := fun p : Gram E × Gram E => (p.1,s))
    (contDiffAt_fst.prodMk contDiffAt_const)).div
    ((contDiffAt_density _ _ hg' he).comp (g,g') (f := fun p : Gram E × Gram E => (p.2,s))
      (contDiffAt_snd.prodMk contDiffAt_const))
    (hg'.density_pos he).ne'

end Gram

end Yamabe.Manifolds

end

end

end OAI
