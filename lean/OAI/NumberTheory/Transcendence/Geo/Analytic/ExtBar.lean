module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtEval

/-! # Complex conjugation on forms

Conjugation acts on coefficients, not reversing products.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Module
open scoped ComplexConjugate

namespace Cov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bar : Cov E →ₗ[ℝ] Cov E where
  toFun ℓ := Complex.conjCLE.toContinuousLinearMap.comp ℓ
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem bar_apply (ℓ : Cov E) (v : E) : bar ℓ v = conj (ℓ v) := by rfl

@[simp] theorem bar_bar (ℓ : Cov E) : bar (bar ℓ) = ℓ := by ext; simp

@[simp] theorem bar_smul (c : ℂ) (ℓ : Cov E) : bar (c • ℓ) = conj c • bar ℓ := by ext; simp

@[simp] theorem bar_dual [FiniteDimensional ℝ E] {I : Type*} (b : Basis I ℝ E) (i : I) :
    bar (dual b i) = dual b i := by ext; simp [dual_apply]

end Cov

namespace Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Lifting with a scalar twist. -/
theorem exists_lift_semilinear {A : Type*} [Semiring A] [Algebra ℂ A] (σ : ℂ →+* ℂ)
    (f : Cov E →ₛₗ[σ] A) (h : ∀ ℓ, f ℓ * f ℓ = 0) :
    ∃ φ : Ext E →+* A, (∀ ℓ, φ (ι ℓ) = f ℓ) ∧
      ∀ c, φ (algebraMap ℂ _ c) = algebraMap ℂ _ (σ c) := by
  have add := f.map_add
  have smul := f.map_smulₛₗ
  let := Algebra.compHom A σ
  let g : Cov E →ₗ[ℂ] A :=
    { toFun := f
      map_add' := add
      map_smul' := smul }
  exact ⟨(lift g h).toRingHom, lift_ι _ _, (lift g h).commutes⟩

private theorem exists_bar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ φ : Ext E →ₐ[ℝ] Ext E, (∀ ℓ, φ (ι ℓ) = ι (Cov.bar ℓ)) ∧
      ∀ c, φ (algebraMap ℂ _ c) = algebraMap ℂ _ (conj c) := by
  let f : Cov E →ₛₗ[conj] Ext E :=
    { toFun := fun ℓ => ι (Cov.bar ℓ)
      map_add' := by simp
      map_smul' := fun c ℓ => by rw [Cov.bar_smul,map_smul] }
  obtain ⟨φ,h,h'⟩ := exists_lift_semilinear conj f (fun _ => ι_sq _)
  refine ⟨{ φ with commutes' := ?_ }, h,h'⟩
  intro c
  rw [IsScalarTower.algebraMap_apply ℝ ℂ (Ext E)]
  simpa using h' (↑c)

def bar : Ext E →ₐ[ℝ] Ext E := (exists_bar E).choose

@[simp] theorem bar_ι (ℓ : Cov E) : bar (ι ℓ) = ι (Cov.bar ℓ) :=
  (exists_bar E).choose_spec.1 _

@[simp] theorem bar_algebraMap (c : ℂ) :
    bar (algebraMap ℂ (Ext E) c) = algebraMap ℂ _ (conj c) :=
  (exists_bar E).choose_spec.2 _

@[simp] theorem bar_smul (c : ℂ) (x : Ext E) : bar (c • x) = conj c • bar x := by
  simp [Algebra.smul_def]

@[simp] theorem bar_bar (x : Ext E) : bar (bar x) = x := by
  induction x using induction <;> simp_all

@[simp] theorem aug_bar (x : Ext E) : aug (bar x) = conj (aug x) := by
  induction x using induction <;> simp_all

theorem bar_wedge {n : ℕ} (v : Fin n → Cov E) :
    bar (wedge n v) = wedge n (fun i => Cov.bar (v i)) := by
  simp [wedge_def, map_list_prod, Function.comp_def]

theorem bar_pull (g : E →L[ℝ] F) (x : Ext F) : bar (pull g x) = pull g (bar x) := by
  induction x using induction with
  | ι =>
    rw [pull_ι, bar_ι, bar_ι, pull_ι, ι_inj]
    ext; simp
  | _ => simp_all

theorem bar_scale (c : ℂ) (x : Ext E) : bar (scale c x) = scale (conj c) (bar x) := by
  induction x using induction <;> simp_all

theorem bar_sign (x : Ext E) : bar (sign x) = sign (bar x) := by simp [sign, bar_scale]

theorem HasDeg.bar {x : Ext E} {n : ℤ} (hx : HasDeg x n) : HasDeg (bar x) n := by
  unfold HasDeg at *
  simpa [bar_scale, map_ofNat] using congrArg Ext.bar hx

theorem proj_bar (n : ℤ) (x : Ext E) : proj n (bar x) = bar (proj n x) := by
  induction x using homogeneous_induction with
  | add => simp_all
  | hom m x hx => rw [hx.bar.proj_eq, hx.proj_eq]; split <;> simp

theorem contract_bar (v : E) (x : Ext E) : contract v (bar x) = bar (contract v x) := by
  induction x using left_induction <;> simp_all [contract_ι_mul]

@[simp] theorem eval_bar {n : ℕ} (v : Fin n → E) (x : Ext E) :
    eval v (bar x) = conj (eval v x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [eval_succ, contract_bar, ih, eval_succ v]

variable {I : Type*} [LinearOrder I]

@[simp] theorem bar_basis_dual (b : Basis I ℝ E) (s : Finset I) :
    bar (basis (Cov.dual b) s) = basis (Cov.dual b) s := by
  simp [basis_apply, bar_wedge]

@[simp] theorem repr_bar_dual (b : Basis I ℝ E) (x : Ext E) (s : Finset I) :
    (basis (Cov.dual b)).repr (bar x) s = conj ((basis (Cov.dual b)).repr x s) := by
  rw [repr_eq_eval _ _ rfl, repr_eq_eval _ _ rfl, eval_bar]

end Ext
end OAI.NumberTheory.Transcendence.Analytic
