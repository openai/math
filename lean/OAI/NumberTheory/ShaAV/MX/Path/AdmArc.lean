module

public import OAI.NumberTheory.ShaAV.MX.Path.AdmKit
public import OAI.NumberTheory.ShaAV.MX.Path.Rat
public import OAI.NumberTheory.ShaAV.Inf.Pair

/-!
# Admissible arcs

The key point for stability is that regular functions can be evaluated
using polynomial fractions. The chosen presentation might have arbitrary
complex coefficients; nevertheless, if the input is admissible and the
result is rational, then the result is admissible. We show this by applying
a linear functional into the ground field to a cross-multiplied identity.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace SAV.PV.Inf

variable {K : Amb} {X : PV} {σ τ : Type}

lemma Adm.rat {p : X.Arc σ} (hp : p.Adm K) : p.Rat K :=
  fun i => (hp.coord i).mem

lemma Adm.base {p : X.Arc σ} (hp : p.Adm K) : X.Rat K p.base :=
  hp.rat.base

private def project (l : ℂ →ₗ[K] K) :
    MvPowerSeries σ ℂ →+ MvPowerSeries σ ℂ where
  toFun f d := l (coeff d f)
  map_zero' := MvPowerSeries.ext fun d => by
    change (l 0 : ℂ) = 0
    simp
  map_add' f g := MvPowerSeries.ext fun d => by
    change (l (coeff d (f + g)) : ℂ) = l (coeff d f) + (l (coeff d g) : ℂ)
    simp

private lemma coeff_project (l : ℂ →ₗ[K] K) (d : σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    coeff d (project l f) = l (coeff d f) := rfl

private lemma project_C (l : ℂ →ₗ[K] K) (c : ℂ) :
    project l (C (σ := σ) c) = C (l c : ℂ) := by
  classical
  ext d
  rw [coeff_project, coeff_C, coeff_C]
  split <;> simp

private lemma project_mul (l : ℂ →ₗ[K] K) (f g : MvPowerSeries σ ℂ)
    (hg : ∀ d, coeff d g ∈ K) :
    project l (f * g) = project l f * g := by
  classical
  ext d
  rw [coeff_project, coeff_mul, coeff_mul, map_sum]
  change algebraMap K ℂ _ = _
  rw [map_sum]
  simp only [coeff_project]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  change (l ((⟨_, hg i.2⟩ : K) • coeff i.1 f) : ℂ) = _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

variable [AdmKit] [NumberField K] [Finite σ] {p : X.Arc σ}

private lemma project_adm (l : ℂ →ₗ[K] K) (hp : p.Adm K)
    (P : MvPolynomial X.ι ℂ) :
    SAV.Adm K (project l (MvPolynomial.aeval p.coord P)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply, project_C]
    exact SAV.Adm.C (l _).property
  | add _ _ h₁ h₂ =>
    rw [map_add, map_add]; exact h₁.add h₂
  | mul_X _ i ih =>
    rw [map_mul, MvPolynomial.aeval_X, project_mul _ _ _ (hp.rat i)]
    exact ih.mul (hp.coord i)

/-- If an evaluation on an admissible arc has coefficients in K, it is
admissible. Thus no height control is needed on a fraction witness. -/
lemma Adm.eval_of_rat (hp : p.Adm K) (f : X → ℂ)
    (h : ∀ d, coeff d (p.eval f) ∈ K) :
    SAV.Adm K (p.eval f) := by
  by_cases hf : X.RegAt p.base f
  · obtain ⟨_, P, Q, hP, hQ, hx, he⟩ := exists_fraction hf
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hx
    let d := project l (MvPolynomial.aeval p.coord Q)
    have hu : IsUnit d := Aug.unit (by
      rw [Aug.res_series, ← coeff_zero_eq_constantCoeff_apply, coeff_project,
        coeff_zero_eq_constantCoeff_apply, ← Aug.res_series, res_aeval_coord, hl]
      simp)
    have hr : d * p.eval f = project l (MvPolynomial.aeval p.coord P) := by
      rw [← mul_eval_eq p hf hP hQ he, project_mul _ _ _ h]
    rw [← one_mul (p.eval f), ← Ring.inverse_mul_cancel d hu, mul_assoc, hr]
    exact (project_adm l hp Q).inverse.mul (project_adm l hp P)
  · have hc := h 0
    rw [coeff_zero_eq_constantCoeff_apply, ← Aug.res_series, res_eval] at hc
    rw [eval_of_not_regAt _ hf, MvPowerSeries.algebraMap_apply]
    exact SAV.Adm.C hc

lemma Adm.form_of_rat (hp : p.Adm K) (n : ℕ) (f : X → ℂ)
    (h : ∀ d, coeff d (p.form n f) ∈ K) :
    SAV.Adm K (p.form n f) :=
  hp.eval_of_rat _ h

lemma adm_lift {x : X} (hx : X.Rat K x) : (X.lift x : X.Arc σ).Adm K :=
  ⟨fun i => by rw [lift_coord, MvPowerSeries.algebraMap_apply]; exact SAV.Adm.C (hx i)⟩

lemma Adm.aff (hp : p.Adm K) (i j : X.ι) : SAV.Adm K (p.aff i j) :=
  (hp.coord j).mul (hp.coord i).inverse

lemma Adm.pair (hp : p.Adm K) {Y : PV} {q : Y.Arc σ} (hq : q.Adm K) :
    (p.pair q).Adm K :=
  ⟨fun _ => (hp.coord _).mul (hq.coord _)⟩

lemma Adm.subst (hp : p.Adm K) [Finite τ] {a : σ → MvPowerSeries τ ℂ}
    (ha : HasSubst a) (hadm : ∀ i, SAV.Adm K (a i)) :
    (p.subst a).Adm K :=
  ⟨fun i => by rw [subst_coord _ ha]; exact (hp.coord i).subst ha hadm⟩

lemma Adm.rename (hp : p.Adm K) [Finite τ] (f : σ → τ) :
    (p.rename f).Adm K :=
  ⟨fun i => (hp.coord i).rename f⟩

end SAV.PV.Inf
