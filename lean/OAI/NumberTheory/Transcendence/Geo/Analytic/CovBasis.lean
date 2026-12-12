module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtBar
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Wirtinger

/-! # Covectors on complex vector spaces

Bases consisting of complex-linear and antilinear covectors.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Module Wirtinger
open Complex (I)
open scoped ComplexConjugate QuickTower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] {J : Type*}
  (b : Basis J ℂ E)

theorem sum_pair_bool {M : Type*} [AddCommMonoid M] [Fintype J] (f : (J ×ₗ Bool) → M) :
    ∑ k, f k = ∑ i, (f (toLex (i, false)) + f (toLex (i, true))) := by
  rw [← toLex.sum_comp f, Fintype.sum_prod_type]
  simp [add_comm]

/-- The underlying real basis, interleaved. -/
def realBasis (b : Basis J ℂ E) : Basis (J ×ₗ Bool) ℝ E :=
  (Complex.basisOneI.smulTower b).reindex <|
    ((Equiv.prodComm _ _).trans ((Equiv.refl J).prodCongr finTwoEquiv)).trans toLex

@[simp] theorem realBasis_false (i : J) : realBasis b (toLex (i, false)) = b i := by
  rw [realBasis, Basis.reindex_apply, Basis.smulTower_apply, Complex.coe_basisOneI]
  exact one_smul ℂ (b i)

@[simp] theorem realBasis_true (i : J) : realBasis b (toLex (i, true)) = I • b i := by
  rw [realBasis, Basis.reindex_apply, Basis.smulTower_apply, Complex.coe_basisOneI]
  rfl

@[simp] theorem repr_realBasis_false (x : E) (i : J) :
    (realBasis b).repr x (toLex (i, false)) = (b.repr x i).re := by
  rw [realBasis, Basis.repr_reindex_apply, Basis.smulTower_repr, Complex.coe_basisOneI_repr]
  rfl

@[simp] theorem repr_realBasis_true (x : E) (i : J) :
    (realBasis b).repr x (toLex (i, true)) = (b.repr x i).im := by
  rw [realBasis, Basis.repr_reindex_apply, Basis.smulTower_repr, Complex.coe_basisOneI_repr]
  rfl

namespace Cov

theorem isMinus_conj : IsMinus Complex.conjCLE.toContinuousLinearMap := by
  intro z; simp

theorem plus_bar (ℓ : Cov E) : plus (bar ℓ) = bar (minus ℓ) :=
  -- bar is postcomposition by conjugation
  by
    have eq (ℓ : Cov E) : bar ℓ = Complex.conjCLE.toContinuousLinearMap.comp ℓ := by ext; simp
    rw [eq, eq, isMinus_conj.plus_post]

theorem minus_bar (ℓ : Cov E) : minus (bar ℓ) = bar (plus ℓ) := by
  rw [← bar_bar (minus (bar ℓ)), ← plus_bar, bar_bar]

theorem isMinus_bar {ℓ : Cov E} : IsMinus (bar ℓ) ↔ IsPlus ℓ := by
  rw [← plus_eq_zero, plus_bar, map_eq_zero_iff _ (Function.LeftInverse.injective bar_bar),
    minus_eq_zero]

theorem isPlus_bar {ℓ : Cov E} : IsPlus (bar ℓ) ↔ IsMinus ℓ := by
  rw [← isMinus_bar, bar_bar]

variable [FiniteDimensional ℝ E]

/-- The complex-linear coordinate functional. -/
def dz (b : Basis J ℂ E) (i : J) : Cov E :=
  LinearMap.toContinuousLinearMap ((b.coord i).restrictScalars ℝ)

theorem dz_apply (i : J) (x : E) : dz b i x = b.repr x i := by rfl

@[simp] theorem dz_basis (i j : J) [Decidable (i = j)] :
    dz b i (b j) = if i = j then 1 else 0 := by
  classical
  rw [dz_apply, Basis.repr_self_apply]
  simp only [@eq_comm _ j i]

@[simp] theorem dz_smul (i : J) (z : ℂ) (x : E) :
    dz b i (z • x) = z * dz b i x := by simp [dz_apply]

theorem isPlus_dz (i : J) : IsPlus (dz b i) := fun _ => dz_smul ..

@[simp] theorem plus_dz (i : J) : plus (dz b i) = dz b i := (isPlus_dz b i).plus_eq
@[simp] theorem minus_dz (i : J) : minus (dz b i) = 0 := (isPlus_dz b i).minus_eq

theorem isMinus_bar_dz (i : J) : IsMinus (bar (dz b i)) :=
  isMinus_bar.mpr (isPlus_dz b i)

theorem dz_as_dual (i : J) :
    dz b i = dual (realBasis b) (toLex (i, false)) + I • dual (realBasis b) (toLex (i, true)) := by
  ext x
  simp [dz_apply, dual_apply, mul_comm I]

theorem bar_dz_as_dual (i : J) :
    bar (dz b i) = dual (realBasis b) (toLex (i, false)) - I • dual (realBasis b) (toLex (i, true)) := by
  simp [dz_as_dual, sub_eq_add_neg]
  exact neg_smul I (dual (realBasis b) (toLex (i,true)))

private def coord (b : Basis J ℂ E) : Cov E →ₗ[ℂ] (J ×ₗ Bool → ℂ) where
  toFun ℓ k := bif (ofLex k).2 then minus ℓ (b (ofLex k).1) else plus ℓ (b (ofLex k).1)
  map_add' _ _ := by ext k; cases h : (ofLex k).2 <;> simp [h]
  map_smul' _ _ := by ext k; cases h : (ofLex k).2 <;> simp [h]

omit [FiniteDimensional ℝ E] in
private theorem inj : Function.Injective (coord b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro ℓ h
  ext x
  change ℓ x = 0
  have pl (i : J) : plus ℓ (b i) = 0 := congrFun h (toLex (i, false))
  have mn (i : J) : minus ℓ (b i) = 0 := congrFun h (toLex (i, true))
  rw [← plus_add_minus_apply]
  suffices plus ℓ x = 0 ∧ minus ℓ x = 0 by rw [this.1, this.2, zero_add]
  induction x using basis_induction b with
  | zero => simp
  | basis i => exact ⟨pl i,mn i⟩
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]

private def coordEquiv [Fintype (J ×ₗ Bool)] (b : Basis J ℂ E) :=
  (coord b).linearEquivOfInjective (inj b) (by
    rw [finrank_cov, finrank_eq_card_basis (realBasis b), finrank_fintype_fun_eq_card])

/-- Holomorphic and antiholomorphic covectors (interleaved). -/
def dzBasis (b : Basis J ℂ E) : Basis (J ×ₗ Bool) ℂ (Cov E) :=
  letI := FiniteDimensional.fintypeBasisIndex (realBasis b)
  Basis.ofEquivFun (coordEquiv b)

theorem repr_dzBasis_false (ℓ : Cov E) (i : J) :
    (dzBasis b).repr ℓ (toLex (i, false)) = plus ℓ (b i) := by
  let := FiniteDimensional.fintypeBasisIndex (realBasis b)
  exact Basis.ofEquivFun_repr_apply (coordEquiv b) ..

theorem repr_dzBasis_true (ℓ : Cov E) (i : J) :
    (dzBasis b).repr ℓ (toLex (i, true)) = minus ℓ (b i) := by
  let := FiniteDimensional.fintypeBasisIndex (realBasis b)
  exact Basis.ofEquivFun_repr_apply (coordEquiv b) ..

@[simp] theorem dzBasis_false (i : J) : dzBasis b (toLex (i, false)) = dz b i := by
  classical
  refine (dzBasis b).ext_elem fun k => ?_
  rw [Basis.repr_self_apply]
  obtain ⟨⟨j,_|_⟩,rfl⟩ := toLex.surjective k <;> simp [repr_dzBasis_false, repr_dzBasis_true]

@[simp] theorem dzBasis_true (i : J) : dzBasis b (toLex (i, true)) = bar (dz b i) := by
  classical
  refine (dzBasis b).ext_elem fun k => ?_
  rw [Basis.repr_self_apply]
  obtain ⟨⟨j,_|_⟩,rfl⟩ := toLex.surjective k <;>
    simp [repr_dzBasis_false, repr_dzBasis_true, plus_bar, minus_bar, apply_ite (⇑(starRingEnd ℂ))]

theorem sum_dz [Fintype J] (ℓ : Cov E) :
    ∑ i, (plus ℓ (b i) • dz b i + minus ℓ (b i) • bar (dz b i)) = ℓ := by
  simpa only [sum_pair_bool, repr_dzBasis_false, repr_dzBasis_true, dzBasis_false, dzBasis_true] using (dzBasis b).sum_repr ℓ

omit [NormedSpace ℂ E] [FiniteDimensional ℝ E] in
theorem zero_smul' (ℓ : Cov E) : (0:ℂ) • ℓ = 0 := zero_smul ℂ ℓ

theorem sum_dz_plus [Fintype J] (ℓ : Cov E) :
    ∑ i, plus ℓ (b i) • dz b i = plus ℓ := by simpa [zero_smul'] using sum_dz b (plus ℓ)

theorem sum_dz_minus [Fintype J] (ℓ : Cov E) :
    ∑ i, minus ℓ (b i) • bar (dz b i) = minus ℓ := by simpa [zero_smul'] using sum_dz b (minus ℓ)

end Cov
end OAI.NumberTheory.Transcendence.Analytic
