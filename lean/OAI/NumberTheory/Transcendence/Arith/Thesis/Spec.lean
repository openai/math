module

public import OAI.NumberTheory.Transcendence.Arith.Thesis.Global
public import OAI.NumberTheory.Transcendence.Arith.Thesis.L

/-! # Tate thesis — interface for Eisenstein series

Assembly node `Thesis.Theory`. Also see independent `Thesis.LTheory` for
Hecke continuation.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis



open CFT

universe u

class Theory : Prop where
  -- Local analysis
  dmul_inf {K : Type u} [Field K] [NumberField K] (w : InfinitePlace K) :
    (Place.inf w).dmul = (Place.inf w).densityDmul

  integrable_dmul {K : Type u} [Field K] [NumberField K] (v : Place K) (hv : v.IsInf) (f : v.Completionˣ → ℂ)
      (hm : Measurable f) :
    Integrable f v.dmul ↔
      Integrable (fun x => f (unitOf x) / v.moduleCharacter x) v.dx

  integral_dmul {K : Type u} [Field K] [NumberField K] (v : Place K) (hv : v.IsInf) (f : v.Completionˣ → ℂ)
      (hm : Measurable f) :
    ∫ t, f t ∂v.dmul =
      ∫ x, f (unitOf x) / v.moduleCharacter x ∂v.dx

  dmul_units {K : Type u} [Field K] [NumberField K] (v : FinPlace K) :
    (Place.fin v).dmul ((Place.fin v).subgroup : Set _) = 1

  map_mul_dx {K : Type u} [Field K] [NumberField K] (v : Place K) (a : v.Completionˣ) :
    Measure.map (fun x => a.val * x) v.dx =
      ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.dx

  fourier_test {K : Type u} [Field K] [NumberField K] {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f) :
    v.Test (v.fourier f)

  fourier_fourier {K : Type u} [Field K] [NumberField K] {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f) (x) :
    v.fourier (v.fourier f) x = f (-x)

  fourier_dilate {K : Type u} [Field K] [NumberField K] (v : Place K) (f : v.Completion → ℂ)
      (a : v.Completionˣ) (x) :
    v.fourier (fun y => f (a.val * y)) x =
      ((v.moduleCharacter a : ℝ) : ℂ)⁻¹ * v.fourier f (a.val⁻¹ * x)

  fourier_basic {K : Type u} [Field K] [NumberField K] :
    ∀ᶠ v : Place K in cofinite, v.fourier v.basic = v.basic

  -- Local Mellin
  localZeta_integrable {K : Type u} [Field K] [NumberField K] (ψ : Hecke K)
      {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f)
      {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : v.Completionˣ => f x * ψ.localTwist v s x) v.dmul

  localZeta_basic {K : Type u} [Field K] [NumberField K] (ψ : Hecke K) (w : FinPlace K)
      (h : ψ.Unramified w) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (Place.fin w) (Place.fin w).basic s =
      (ψ.eulerDen w s)⁻¹

  localZeta_unitTest {K : Type u} [Field K] [NumberField K] (ψ : Hecke K) (w : FinPlace K) (s) :
    ψ.localZeta (Place.fin w)
      (CFT.Char.unitTest _ ((ψ.component (Place.fin w))⁻¹)) s = 1

  -- Unfolding
  integrable_periodize {K : Type u} [Field K] [NumberField K] {f : Idele K → ℂ} (hf : Integrable f (Idele.dmul K)) :
    Integrable (Idele.periodize f) (Idele.classSlice K)

  integral_periodize {K : Type u} [Field K] [NumberField K] {f : Idele K → ℂ} (hf : Integrable f (Idele.dmul K)) :
    ∫ t, Idele.periodize f t ∂Idele.classSlice K = ∫ t, f t ∂Idele.dmul K

  periodize_bound {K : Type u} [Field K] [NumberField K] {f : Idele K → ℂ} (hf : Integrable f (Idele.dmul K)) :
    ∫ t, ‖Idele.periodize f t‖ ∂Idele.classSlice K ≤ ∫ t, ‖f t‖ ∂Idele.dmul K

  -- Euler (basic = characteristic function of *units* here)
  tensorMul_integrals {K : Type u} [Field K] [NumberField K] (f : ∀ v : Place K, v.Completionˣ → ℂ)
      (hm : ∀ v, Measurable (f v)) (hi : ∀ v, Integrable (f v) v.dmul)
      (he : ∀ᶠ v in cofinite,
        f v = (v.subgroup : Set _).indicator (fun _ => 1)) :
    Integrable (tensorMul f) (Idele.dmul K) ∧
    (∫ t, tensorMul f t ∂Idele.dmul K) = (∏ᶠ v, ∫ x, f v x ∂v.dmul) ∧
    (∫ t, ‖tensorMul f t‖ ∂Idele.dmul K) = ∏ᶠ v, ∫ x, ‖f v x‖ ∂v.dmul

  -- Poisson summation
  summable_height {K : Type u} [Field K] [NumberField K] :
    Summable (fun x : K => ((Adele.height (algebraMap K (Adele K) x))^3)⁻¹)

  summable_test {K : Type u} [Field K] [NumberField K] {f : Tests K} (hf : Test f) :
    Summable (fun x : K => tensor f (algebraMap K (Adele K) x))

  hat_test {K : Type u} [Field K] [NumberField K] {f : Tests K} (hf : Test f) :
    Test (hat f)

  poisson {K : Type u} [Field K] [NumberField K] {f : Tests K} (hf : Test f) :
    ∑' x : K, tensor f (algebraMap K (Adele K) x) =
      ∑' x : K, tensor (hat f) (algebraMap K (Adele K) x)

  prod_psi {K : Type u} [Field K] [NumberField K] (x : K) :
    ∏ᶠ v : Place K, v.psi (algebraMap K v.Completion x) = 1

  prod_zetaTwist {K : Type u} [Field K] [NumberField K] (ψ : Hecke K) (s) (t : Idele K) :
    Function.HasFiniteMulSupport (fun v => ψ.localTwist v s (t v)) ∧
    ψ.zetaTwist s t = ∏ᶠ v, ψ.localTwist v s (t v)

  -- Centered theta zeta integral
  thetaZeta_integrable {K : Type u} [Field K] [NumberField K] (ψ : Hecke K)
      {f : Tests K} (hf : Test f) (h₀ : tensor f 0 = 0) (h₁ : tensor (hat f) 0 = 0) (s) :
    Integrable (fun t => theta f t * ψ.zetaTwist s t) (Idele.classSlice K)

  thetaZeta_analytic {K : Type u} [Field K] [NumberField K] (ψ : Hecke K)
      {f : Tests K} (hf : Test f) (h₀ : tensor f 0 = 0) (h₁ : tensor (hat f) 0 = 0) (s) :
    AnalyticAt ℂ (ψ.thetaZeta f) s

  thetaZeta_hasProd {K : Type u} [Field K] [NumberField K] (ψ : Hecke K)
      {f : Tests K} (hf : Test f) (h₀ : tensor f 0 = 0)
      {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (ψ.thetaZeta f s)

variable {K : Type u} [Field K] [NumberField K]

lemma hasProd_places {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    (f : Place K → M) {p : M} (h : HasProd (fun v => f (.fin v)) p) :
    HasProd f ((∏ v, f (.inf v)) * p) := by
  let e : InfinitePlace K ⊕ FinPlace K ≃ Place K :=
    { toFun := Sum.elim Place.inf Place.fin
      invFun := fun v =>
        match v with
        | .inf w => .inl w
        | .fin w => .inr w
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro x; cases x <;> rfl }
  apply e.hasProd_iff.mp
  exact HasProd.sum (hasProd_fintype _) h

lemma hasProd_places_except {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    (f : Place K → M) (S : Finset (FinPlace K)) {p : M}
    (h : HasProd (fun v => if v ∈ S then 1 else f (.fin v)) p) :
    HasProd f ((∏ v, f (.inf v)) * ((∏ v ∈ S, f (.fin v)) * p)) := by
  apply hasProd_places
  have hS : HasProd (fun v => if v ∈ S then f (.fin v) else 1) (∏ v ∈ S, f (.fin v)) := by
    have eq : (∏ v ∈ S, if v ∈ S then f (.fin v) else 1) = ∏ v ∈ S, f (.fin v) :=
      Finset.prod_congr rfl fun _ hv => ite_eq_left hv
    rw [←eq]
    exact hasProd_prod_of_ne_finset_one (fun _ hv => ite_eq_right hv)
  convert! hS.mul h using 1
  funext v; by_cases hv : v ∈ S <;> simp [hv]

lemma Theory.thetaZeta_eq [Theory.{u}] [LTheory.{u}] (ψ : Hecke K)
    {f : Tests K} (hf : Test f) (h₀ : tensor f 0 = 0)
    (S : Finset (FinPlace K))
    (hu : ∀ v ∉ S, ψ.Unramified v)
    (hb : ∀ v ∉ S, f (.fin v) = (Place.fin v).basic)
    {s : ℂ} (hs : 1 < s.re) :
    ψ.thetaZeta f s =
      (∏ v, ψ.localZeta (.inf v) (f (.inf v)) s) *
      ((∏ v ∈ S, ψ.localZeta (.fin v) (f (.fin v)) s) * ψ.L S s) := by
  refine (Theory.thetaZeta_hasProd ψ hf h₀ hs).unique (hasProd_places_except _ S ?_)
  convert! ψ.L_hasProd S hs using 1
  funext v
  by_cases hv : v ∈ S
  · simp [hv]
  simpa only [ite_eq_right hv, hb v hv] using
    Theory.localZeta_basic ψ v (hu v hv) (zero_lt_one.trans hs)

end OAI.NumberTheory.Transcendence.Arith.Thesis
