module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient

public import Mathlib.Analysis.Analytic.Polynomial
public import OAI.NumberTheory.Transcendence.Geo.Theta.Moment
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaAnalytic
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.DomainAPI
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.CMAPI

/-!
# Algebraicity of theta ratios over qbar(chart coordinates)

The transcendence-degree bound of `ThetaUniform` is stated over ℂ.
Here we descend. For slices we can use a density of arithmetic points,
once we have CM arithmeticity. For the prior full Siegel step, we
use moment uniqueness (q-expansion method, testing integer dilates).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Theta

open Exponential.Siegel hiding C X
open Filter Matrix Topology
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {τ : Mat g}


namespace Descent

open MvPolynomial

variable {σ : Type*}

abbrev Functional := ℂ →ₗ[qbar] qbar

variable (P : Functional)

/-- With target ℂ. -/
def endo : ℂ →+ ℂ := (algebraMap qbar ℂ).toAddMonoidHom.comp P.toAddMonoidHom

lemma endo_mul (x : ℂ) {y : ℂ} (h : y ∈ qbar) : endo P (x * y) = endo P x * y := by
  rw [mul_comm, mul_comm _ y]
  let y' : qbar := ⟨y,h⟩
  change algebraMap qbar ℂ (P (y' • x)) = _
  rw [P.map_smul, smul_eq_mul, map_mul]
  rfl

def project (p : MvPolynomial σ ℂ) : MvPolynomial σ qbar :=
  AddMonoidAlgebra.map P.toAddMonoidHom p

lemma coeff_project (p : MvPolynomial σ ℂ) (m) :
    coeff m (project P p) = P (coeff m p) :=
  coeff_addMonoidAlgebraMap P.toAddMonoidHom p m

lemma project_C (x : ℂ) :
    project (σ := σ) P (C x) = C (P x) := by
  classical
  apply MvPolynomial.ext
  intro m
  change coeff m (project P (C x)) = coeff m (C (P x))
  rw [coeff_project, coeff_C_apply, coeff_C_apply]
  split <;> simp

lemma project_add (p q : MvPolynomial σ ℂ) :
    project P (p + q) = project P p + project P q := by
  apply MvPolynomial.ext
  intro m
  change coeff m (project P (p + q)) = coeff m (project P p + project P q)
  rw [coeff_project, coeff_add_apply, coeff_add_apply, map_add, coeff_project, coeff_project]

lemma project_mul_X (p : MvPolynomial σ ℂ) (i : σ) :
    project P (p * X i) = project P p * X i := by
  classical
  apply MvPolynomial.ext
  intro m
  change coeff m (project P (p * X i)) = coeff m (project P p * X i)
  rw [coeff_project, mul_comm p, mul_comm (project P p), coeff_X_mul_apply, coeff_X_mul_apply]
  split <;> simp [coeff_project]

lemma aeval_project (p : MvPolynomial σ ℂ) {x : σ → ℂ} (hx : ∀ i, x i ∈ qbar) :
    aeval x (project P p) = endo P (eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C => rw [project_C, aeval_C, eval_C]; rfl
  | add _ _ h h' => rw [project_add, map_add, map_add, map_add, h, h']
  | mul_X _ i h =>
    rw [project_mul_X, map_mul, map_mul, h, aeval_X, eval_X, endo_mul P _ (hx i)]

lemma exists_project_ne_zero {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    ∃ P : Functional, project P p ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, coeff m p ≠ 0 := by
    simpa [MvPolynomial.ext_iff] using hp
  obtain ⟨P, hP⟩ := Module.Projective.exists_dual_ne_zero qbar hm
  exact ⟨P, fun h => hP (by rw [← coeff_project, h, coeff_zero_apply])⟩

def ray (τ : Mat g) (n : ℕ) := ((n + 1 : ℕ) : ℂ) • τ

lemma ray_zero (τ : Mat g) : ray τ 0 = τ := by simp [ray]

lemma ray_siegel (h : IsSiegel τ) (n : ℕ) : IsSiegel (ray τ n) := by
  refine ⟨h.1.smul _, ?_⟩
  have he : Y (ray τ n) = (n + 1 : ℝ) • Y τ := by ext; simp [ray, Y]
  rw [he]
  exact h.2.smul (by positivity)

open Moment

lemma projects_mul {f f' : ℕ → ℂ} (hf : Projects (endo P) f f') (h : IsSiegel τ)
    (χ : TChar g) :
    Projects (endo P)
      (fun n => f n * θ₀ χ (ray τ n))
      (fun n => f' n * θ₀ χ (ray τ n)) := by
  let u (i : Fin g → ℤ) : Fin g → ℚ := fun j => i j + χ.1 j
  let a i := phase (u i ⬝ᵥ χ.2)
  let b := θterm (fun i => (χ.1 i : ℂ)) 0 τ 0
  have hr : Rep b a (fun n => θ₀ χ (ray τ n)) := by
    intro n
    have hs := (ray_siegel h n).summable (fun i => χ.1 i) (fun i => χ.2 i) 0
    convert! hs.hasSum using 1
    funext i
    dsimp [a, b, θterm, θexp, ray]
    rw [← phase_dot, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hu : (fun j => (u i j : ℂ)) =
        (fun j => (i j : ℂ)) + (fun j => (χ.1 j : ℂ)) := by ext; simp [u]
    rw [hu, zero_add, zero_add, dotProduct_zero, smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    ring
  exact hf.mul (h.summable ..) hr fun x _ => endo_mul P x (phase_mem _)

def ratios (a : σ → TChar g) (b : TChar g) (τ : Mat g) (i : σ) :=
  θ₀ (a i) τ / θ₀ b τ

lemma projects_poly (a : σ → TChar g) (b : TChar g)
    (p : MvPolynomial σ ℂ) (h : IsSiegel τ) :
    ∀ᶠ d : ℕ in atTop,
      Projects (endo P)
        (fun n => eval (ratios a b (ray τ n)) p * θ₀ b (ray τ n) ^ d)
        (fun n => aeval (ratios a b (ray τ n)) (project P p) * θ₀ b (ray τ n) ^ d) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    refine .of_forall fun d => ?_
    simp only [eval_C, project_C, aeval_C]
    induction d with
    | zero => simp; exact Projects.const (endo P) x
    | succ d hd => simp_rw [pow_succ, ← mul_assoc]; exact projects_mul P hd h b
  | add p q hp hq =>
    filter_upwards [hp, hq] with d hp hq
    simp only [project_add, map_add, add_mul]
    exact hp.add hq
  | mul_X p i hp =>
    obtain ⟨d₀, hp⟩ := eventually_atTop.1 hp
    refine eventually_atTop.2 ⟨d₀ + 2, ?_⟩
    rintro (_ | d) hd
    · omega
    have hd0 : d ≠ 0 := by omega
    have e (z x y : ℂ) : z * (x / y) * y ^ (d+1) = z * y ^ d * x := by
      rcases eq_or_ne y 0 with rfl | hy
      · simp [zero_pow hd0]
      rw [pow_succ]
      field_simp
    simp only [project_mul_X, map_mul, aeval_X, eval_X, ratios, e]
    exact projects_mul P (hp d (by omega)) h (a i)

/-- Descent property for the locus. -/
def Works (S : Set (Mat g)) : Prop :=
  ∀ {σ : Type} (a : σ → TChar g) (b : TChar g) (p : MvPolynomial σ ℂ),
    (∀ τ ∈ S, θ₀ b τ ≠ 0 → eval (ratios a b τ) p = 0) →
    ∀ τ ∈ S, θ₀ b τ ≠ 0 → aeval (ratios a b τ) (project P p) = 0

lemma works_full : Works P {τ : Mat g | IsSiegel τ} := by
  intro σ a b p hp τ h hτ
  obtain ⟨d,hd,hpos⟩ := ((projects_poly P a b p h).and (eventually_gt_atTop 0)).exists
  have hf n : eval (ratios a b (ray τ n)) p * θ₀ b (ray τ n) ^ d = 0 := by
    by_cases hne : θ₀ b (ray τ n) = 0
    · simp [hne, zero_pow hpos.ne']
    rw [hp _ (ray_siegel h n) hne, zero_mul]
  have hzero := hd.eq_zero hf 0
  rw [ray_zero] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero _ hτ)

lemma works_slice [CMArithmetic] [CMDensity] (D : Loc g) : Works P (loc D) := by
  intro σ a b p hp τ h hτ
  by_contra hne
  have ha : AnalyticAt ℂ (fun τ => aeval (ratios a b τ) (project P p)) τ :=
    .aeval_mvPolynomial (fun i =>
      (h.1.analyticAt_θ₀ _).div (h.1.analyticAt_θ₀ b) hτ) _
  have hdense := mem_closure_iff_frequently.mp (CMDensity.density D h)
  obtain ⟨z, ⟨hz, hcm⟩, hθ, hn⟩ := (hdense.and_eventually
    (((h.1.analyticAt_θ₀ b).continuousAt.eventually_ne hτ).and
      (ha.continuousAt.eventually_ne hne))).exists
  obtain ⟨E,_,_,_,hc⟩ := hcm
  have har := CMArithmetic.arithmetic E hz.1 hc
  apply hn
  rw [aeval_project P _ (x := ratios a b z) (fun _ => har _ _), hp z hz hθ, map_zero]

end Descent

/-! ## Local chart output -/

open MvPolynomial

structure Chart (S : Set (Mat g)) (τ : Mat g) (b : TChar g) where
  d : ℕ
  y : Mat g → Fin d → ℂ
  param : (Fin d → ℂ) → Mat g
  siegel : ∀ z ∈ S, IsSiegel z
  mem : τ ∈ S
  ne : θ₀ b τ ≠ 0
  cont : ∀ z ∈ S, θ₀ b z ≠ 0 → ContinuousAt y z
  arithmetic : ∀ z, IsArithmetic z → ∀ i, y z i ∈ qbar
  analytic : AnalyticAt ℂ param (y τ)
  left : ∀ᶠ t in 𝓝 (y τ), param t ∈ S ∧ y (param t) = t
  right : ∀ᶠ z in 𝓝[S] τ, param (y z) = z
  alg : ∀ a, ∃ p : MvPolynomial (Option (Fin d)) qbar, p ≠ 0 ∧
    ∀ z ∈ S, θ₀ b z ≠ 0 →
      aeval (Option.elim' (θ₀ a z / θ₀ b z) (y z)) p = 0

namespace Chart

variable {S : Set (Mat g)} {b : TChar g} (c : Chart S τ b)

lemma center : c.param (c.y τ) = τ :=
  c.right.self_of_nhdsWithin c.mem

lemma tendsto : Tendsto c.param (𝓝 (c.y τ)) (𝓝 τ) := by
  simpa only [ContinuousAt, c.center] using! c.analytic.continuousAt

lemma eventually_ne : ∀ᶠ t in 𝓝 (c.y τ), θ₀ b (c.param t) ≠ 0 :=
  c.tendsto.eventually (((c.siegel τ c.mem).analyticAt_θ₀ b).continuousAt.eventually_ne c.ne)

def ratio (a : TChar g) (t : Fin c.d → ℂ) : ℂ :=
  θ₀ a (c.param t) / θ₀ b (c.param t)

lemma analytic_ratio (a : TChar g) : AnalyticAt ℂ (c.ratio a) (c.y τ) := by
  have h := c.siegel _ c.left.self_of_nhds.1
  exact ((h.analyticAt_θ₀ a).div (h.analyticAt_θ₀ b) c.eventually_ne.self_of_nhds).comp c.analytic

lemma alg_ratio (a : TChar g) :
    ∃ p : MvPolynomial (Option (Fin c.d)) qbar, p ≠ 0 ∧
      ∀ᶠ t in 𝓝 (c.y τ), aeval (Option.elim' (c.ratio a t) t) p = 0 := by
  obtain ⟨p,hp,h⟩ := c.alg a
  refine ⟨p,hp,?_⟩
  filter_upwards [c.left, c.eventually_ne] with t ht hne
  simpa only [ht.2] using! h _ ht.1 hne

open Descent in
lemma of_uniform (hs : ∀ z ∈ S, IsSiegel z) (h : τ ∈ S) (hb : θ₀ b τ ≠ 0)
    (hu : ThetaUniform S) (hw : ∀ P, Works P S) :
    Nonempty (Chart S τ b) := by
  obtain ⟨d,_,hc,ha⟩ := hu
  obtain ⟨a,_,f,hf,hl,hr⟩ := hc τ h b hb
  refine ⟨⟨d, ratios a b, f, hs, h, hb, ?_, fun z hz _ => hz _ _, hf, hl, hr, ?_⟩⟩
  · intro z hz hne
    exact continuousAt_pi.mpr fun i =>
      (((hs _ hz).analyticAt_θ₀ _).div ((hs _ hz).analyticAt_θ₀ b) hne).continuousAt
  · intro χ
    let x := Option.elim' χ a
    obtain ⟨p,hp,hp'⟩ := ha x (fun _ => b)
    obtain ⟨P,hP⟩ := exists_project_ne_zero hp
    refine ⟨_, hP, fun z hz hne => ?_⟩
    rw [show Option.elim' (θ₀ χ z / θ₀ b z) (ratios a b z) = ratios x b z by
      funext i; cases i <;> rfl]
    exact hw P x b p (fun _ h h' => hp' _ h (fun _ => h')) z hz hne

lemma full [FullThetaUniform] (h : IsSiegel τ) (hb : θ₀ b τ ≠ 0) :
    Nonempty (Chart {z | IsSiegel z} τ b) :=
  of_uniform (fun _ => id) h hb (FullThetaUniform.full _) Descent.works_full

lemma slice [SliceThetaUniform] [CMDensity] [CMArithmetic] (D : Loc g)
    (h : τ ∈ loc D) (hb : θ₀ b τ ≠ 0) : Nonempty (Chart (loc D) τ b) :=
  of_uniform (fun _ h => h.1) h hb (SliceThetaUniform.slice D ⟨τ,h⟩)
    (fun P => Descent.works_slice P D)

end Chart

end OAI.NumberTheory.Transcendence.Theta
