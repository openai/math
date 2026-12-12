module

public import OAI.NumberTheory.Transcendence.Shared.TensorAnalysis
public import OAI.NumberTheory.Transcendence.Shared.IsPoly
public import OAI.NumberTheory.Transcendence.Shared.HarmonicMetric
public import OAI.NumberTheory.Transcendence.Shared.Laplacian
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Matrix.Order
/-!
# Tensor powers of harmonic metrics

Includes polynomiality, positivity, derivative API and a general
functoriality principle for harmonic connections.

Also gives a subharmonic mean inequality with equality case, both
general and specialized to the log-energy of a harmonic metric.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix TPower Filter
open scoped Matrix.Norms.Elementwise

variable {m n p q d : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [Fintype d] [DecidableEq d]

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {R : Type*} [NormedCommRing R] [NormedAlgebra 𝕜 R]

@[fun_prop] lemma IsPoly.piKVec {a : d → Type*} [∀ k, Fintype (a k)] :
    IsPoly 𝕜 (fun v : ∀ k, a k → R => piKVec v) :=
  IsPoly.pi_iff.mpr fun i => IsPoly.prod fun k _ => (IsPoly.eval k).apply (i k)

@[fun_prop] lemma IsPoly.tmat : IsPoly 𝕜 (fun A : Matrix m n R => tmat d A) :=
  IsPoly.matrix_iff.mpr fun i j => IsPoly.prod fun k _ => IsPoly.id.entry (i k) (j k)

variable [DecidableEq m]

lemma IsPoly.slot_fun (k : d) : IsPoly 𝕜 (fun A : Matrix m m R => slot k A) := by
  refine IsPoly.matrix_iff.mpr fun i j => ?_
  simp only [slot_apply']
  exact (IsPoly.id.entry _ _).mul IsPoly.const

lemma IsPoly.tLie_fun : IsPoly 𝕜 (fun A : Matrix m m R => tLie d A) := by
  simp only [tLie_apply]
  exact IsPoly.sum fun k _ => IsPoly.slot_fun k

end

namespace TPower

omit [Fintype m] [Fintype n] [DecidableEq d] in
lemma tmat_conjTranspose {R : Type*} [CommSemiring R] [StarRing R]
    (A : Matrix m n R) : tmat d Aᴴ = (tmat d A)ᴴ := by
  change tmat d ((A.map (starRingEnd R))ᵀ) = _
  rw [tmat_transpose, tmat_map]; rfl

omit [Fintype m] in
lemma tLie_conjTranspose {R : Type*} [CommSemiring R] [StarRing R] [DecidableEq m]
    (A : Matrix m m R) : tLie d Aᴴ = (tLie d A)ᴴ := by
  change tLie d ((A.map (starRingEnd R))ᵀ) = _
  rw [tLie_transpose, tLie_map]; rfl

section
open scoped ComplexOrder MatrixOrder
variable {R : Type*} [RCLike R]

omit [DecidableEq d] in
lemma tmat_posSemidef {A : Matrix m m R} (h : A.PosSemidef) :
    (tmat d A).PosSemidef := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  change (tmat d (Bᴴ * B)).PosSemidef
  rw [tmat_mul, tmat_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq d] in
lemma tmat_posDef {A : Matrix m m R} (h : A.PosDef) :
    (tmat d A).PosDef := by
  classical
  exact (tmat_posSemidef h.posSemidef).posDef_iff_isUnit.mpr (isUnit_tmat h.isUnit)

end

open MatrixApprox
variable {a b : d → Type*}

section
omit [Fintype m] [Fintype n] [DecidableEq d]
variable {R : Type*} [CommMonoid R] [TopologicalSpace R] [ContinuousMul R]

@[fun_prop] lemma continuous_piKronecker :
    Continuous (fun v : ∀ k, Matrix (a k) (b k) R => piKronecker v) := by
  refine continuous_matrix fun i j => ?_
  simp only [piKronecker_apply]
  fun_prop

end

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
variable {R : Type*} [NormedCommRing R] [NormedAlgebra 𝕜 R]
variable [∀ k, Fintype (a k)] [∀ k, Fintype (b k)]

lemma fderiv_piKVec (v w : ∀ k, a k → R) :
    fderiv 𝕜 piKVec v w = ∑ k, piKVec (Function.update v k (w k)) := by
  let L : ContinuousMultilinearMap 𝕜 (fun k => a k → R) _ :=
    ⟨piKVecMulti.restrictScalars 𝕜, continuous_piKVec⟩
  exact (DFunLike.congr_fun (L.hasFDerivAt v).fderiv w).trans (L.linearDeriv_apply v w)

lemma fderiv_piKronecker (v w : ∀ k, Matrix (a k) (b k) R) :
    fderiv 𝕜 piKronecker v w = ∑ k, piKronecker (Function.update v k (w k)) := by
  let L : ContinuousMultilinearMap 𝕜 (fun k => Matrix (a k) (b k) R) _ :=
    ⟨piKroneckerMulti.restrictScalars 𝕜, continuous_piKronecker⟩
  exact (DFunLike.congr_fun (L.hasFDerivAt v).fderiv w).trans (L.linearDeriv_apply v w)

@[fun_prop]
lemma isPoly_piKronecker : IsPoly 𝕜 (fun v : ∀ k, Matrix (a k) (b k) R => piKronecker v) :=
  IsPoly.matrix_iff.mpr fun i j => IsPoly.prod fun k _ => (IsPoly.eval k).entry (i k) (j k)

lemma fderiv_tmat (A X : Matrix m n R) :
    fderiv 𝕜 (tmat d) A X =
      ∑ k : d, piKronecker (Function.update (fun _ => A) k X) := by
  let L := ContinuousLinearMap.pi (fun _ : d => ContinuousLinearMap.id 𝕜 (Matrix m n R))
  exact (DFunLike.congr_fun
    (((isPoly_piKronecker 𝕜).differentiable (L A)).hasFDerivAt.comp A L.hasFDerivAt).fderiv
      X).trans (fderiv_piKronecker 𝕜 (L A) (L X))

lemma fderiv_tmat_one [DecidableEq n] (X : Matrix n n R) :
    fderiv 𝕜 (tmat d) 1 X = tLie d X := by
  rw [fderiv_tmat, tLie_apply]
  rfl

lemma fderiv_tmat_mul_right (A : Matrix m n R) (B X : Matrix n p R) :
    fderiv 𝕜 (tmat d) (A * B) (A * X) = tmat d A * fderiv 𝕜 (tmat d) B X := by
  rw [fderiv_tmat, fderiv_tmat, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tmat, ← piKronecker_mul]
  congr 1
  funext i
  rcases eq_or_ne i k with rfl|hne <;> simp [*]

lemma fderiv_tmat_mul_left (A X : Matrix m n R) (B : Matrix n p R) :
    fderiv 𝕜 (tmat d) (A * B) (X * B) = fderiv 𝕜 (tmat d) A X * tmat d B := by
  rw [fderiv_tmat, fderiv_tmat, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tmat, ← piKronecker_mul]
  congr 1
  funext i
  rcases eq_or_ne i k with rfl|hne <;> simp [*]

lemma fderiv_tmat_right [DecidableEq n] (A : Matrix m n R) (X : Matrix n n R) :
    fderiv 𝕜 (tmat d) A (A * X) = tmat d A * tLie d X := by
  simpa only [Matrix.mul_one, fderiv_tmat_one] using
    fderiv_tmat_mul_right (d := d) 𝕜 A 1 X

lemma fderiv_tmat_left [DecidableEq m] (A : Matrix m n R) (X : Matrix m m R) :
    fderiv 𝕜 (tmat d) A (X * A) = tLie d X * tmat d A := by
  simpa only [Matrix.one_mul, fderiv_tmat_one] using
    fderiv_tmat_mul_left (d := d) 𝕜 1 X A

lemma fderiv_piKVec_tLie [DecidableEq m] (v : d → m → R) (X : Matrix m m R) :
    fderiv 𝕜 piKVec v (fun k => X *ᵥ v k) = tLie d X *ᵥ piKVec v := by
  rw [fderiv_piKVec, tLie_mulVec_piKVec]

variable {𝕜} {f : 𝕜 → Matrix m n R} {z : 𝕜}

lemma hasDerivAt_tmat_right [DecidableEq n] {X : Matrix n n R}
    (hf : HasDerivAt f (f z * X) z) :
    HasDerivAt (fun x => tmat d (f x)) (tmat d (f z) * tLie d X) z := by
  rw [← fderiv_tmat_right 𝕜]
  exact (IsPoly.tmat.differentiable _).hasFDerivAt.comp_hasDerivAt z hf

lemma hasDerivAt_tmat_left [DecidableEq m] {X : Matrix m m R}
    (hf : HasDerivAt f (X * f z) z) :
    HasDerivAt (fun x => tmat d (f x)) (tLie d X * tmat d (f z)) z := by
  rw [← fderiv_tmat_left 𝕜]
  exact (IsPoly.tmat.differentiable _).hasFDerivAt.comp_hasDerivAt z hf

@[fun_prop] lemma differentiable_tmat :
    Differentiable 𝕜 (fun A : Matrix m n R => tmat d A) :=
  IsPoly.tmat.differentiable

@[fun_prop] lemma analyticAt_tmat {A : Matrix m n R} :
    AnalyticAt 𝕜 (tmat d) A :=
  IsPoly.tmat.analyticAt A

@[fun_prop] lemma differentiable_piKVec :
    Differentiable 𝕜 (fun v : ∀ k, a k → R => piKVec v) :=
  (IsPoly.piKVec (a := a)).differentiable

@[fun_prop] lemma analyticAt_piKVec {v : ∀ k, a k → R} :
    AnalyticAt 𝕜 piKVec v :=
  (IsPoly.piKVec (a := a)).analyticAt v

end TPower

/-! ## Harmonic connections: functoriality -/

namespace HarmonicMetric
open Laplacian Topology

private lemma vectorField {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (A : E →L[ℝ] E) (B : F →L[ℝ] F)
    (h : ∀ᶠ y in 𝓝 x, fderiv ℝ f y (A y) = B (f y)) :
    fderiv ℝ f x (A (A x)) + fderiv ℝ (fderiv ℝ f) x (A x) (A x) =
      B (B (f x)) := by
  have hd := ((hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have hg := (hd.clm_apply A.hasFDerivAt).congr_of_eventuallyEq
    (show B ∘ f =ᶠ[𝓝 x] _ from h.mono fun _ h => h.symm)
  rw [← h.self_of_nhds]
  exact DFunLike.congr_fun (hg.unique (B.hasFDerivAt.comp x
    (hf.differentiableAt (by simp)).hasFDerivAt)) (A x)

variable {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜']
variable {P : ℂ → Matrix m n 𝕜} {A : ℂ → Matrix n n 𝕜} {z : ℂ}

private def right (T : Matrix n n 𝕜) : Matrix m n 𝕜 →L[ℝ] Matrix m n 𝕜 :=
  LinearMap.toContinuousLinearMap {
    toFun X := X * T
    map_add' _ _ := Matrix.add_mul _ _ _
    map_smul' _ _ := Matrix.smul_mul _ _ _
  }

lemma Connection.chain (h : Connection P A z)
    {f : Matrix m n 𝕜 → Matrix p q 𝕜'}
    (hf : ContDiffAt ℝ 2 f (P z))
    (B : ℂ → Matrix q q 𝕜')
    (he : ∀ t, ∀ᶠ X in 𝓝 (P z), fderiv ℝ f X (X * A t) = f X * B t) :
    Connection (f ∘ P) B z where
  contDiffAt := hf.comp _ h.contDiffAt
  deriv t := by
    calc
      _ = fderiv ℝ f (P z) (fderiv ℝ P z t) := DFunLike.congr_fun
        (fderiv_comp _ (hf.differentiableAt (by simp)) h.differentiableAt) t
      _ = _ := by rw [h.deriv]; exact (he t).self_of_nhds
  lap := by
    rw [Lap.comp Complex.orthonormalBasisOneI hf h.contDiffAt, h.lap,
      Matrix.mul_add, map_add, Fin.sum_univ_two, add_add_add_comm, Matrix.mul_add]
    simp [← Matrix.mul_assoc]
    erw [h.deriv, h.deriv]
    exact congrArg₂ (· + ·)
      (vectorField hf (right (A 1)) (right (B 1)) (he _))
      (vectorField hf (right (A Complex.I)) (right (B Complex.I)) (he _))

lemma Connection.tmat [DecidableEq n] (h : Connection P A z) :
    Connection (fun w => tmat d (P w)) (fun t => tLie d (A t)) z :=
  h.chain analyticAt_tmat.contDiffAt _
    (fun _ => Eventually.of_forall (fun _ => fderiv_tmat_right ℝ _ _))

lemma HarmonicAt.tmat (h : HarmonicAt P z) :
    HarmonicAt (fun w => tmat d (P w)) z := by
  classical
  exact h.choose_spec.tmat.harmonicAt

end HarmonicMetric

/-! ## Subharmonic mean inequality -/

namespace Lap

open Metric Set Topology MeasureTheory Laplacian Real

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {s : Set ℂ} {a b : ℝ}

private def paramD (f : ℂ × ℝ → F) : ℂ × ℝ → ℂ →L[ℝ] F :=
  fun p => fderiv ℝ (fun z => f (z, p.2)) p.1

variable {f : ℂ × ℝ → F}
section
omit [CompleteSpace F]

private lemma paramD_cont {k : WithTop ℕ∞}
    (h : ∀ z ∈ s, ∀ t, ContDiffAt ℝ (k+1) f (z,t)) :
    ∀ z ∈ s, ∀ t, ContDiffAt ℝ k (paramD f) (z,t) := by
  intro z hz t
  exact ContDiffAt.fderiv (f := fun p : ℂ × ℝ => fun w => f (w,p.2))
    ((h z hz t).comp ((z,t),z) (f := fun x : (ℂ × ℝ) × ℂ => (x.2,x.1.2)) (by fun_prop))
    contDiffAt_fst le_rfl

omit [NormedSpace ℝ F] in
private lemma param_cont {z : ℂ}
    (h : ∀ t, ContinuousAt f (z,t)) : Continuous (fun t => f (z,t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h t).comp (f := fun x => (z,x)) (by fun_prop)

private lemma param_integral_cont
    (h : ContinuousOn f (s ×ˢ univ)) :
    ContinuousOn (fun z => ∫ t in a..b, f (z,t)) s := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact h.comp_continuous (f := fun x : s × ℝ => (x.1.val,x.2)) (by fun_prop) (fun x => ⟨x.1.property, trivial⟩)

private lemma param_deriv (hs : IsOpen s)
    (h : ∀ z ∈ s, ∀ t, ContDiffAt ℝ 1 f (z,t)) {z : ℂ} (hz : z ∈ s) :
    HasFDerivAt (fun w => ∫ t in a..b, f (w,t)) (∫ t in a..b, paramD f (z,t)) z := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hz)
  have hd w hw t := (paramD_cont (k := 0) h w hw t).continuousAt
  obtain ⟨B,hB⟩ := ((isCompact_closedBall z r).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
    (f := paramD f) (fun x hx => (hd x.1 (hsub hx.1) x.2).continuousWithinAt)
  have hc w hw := param_cont fun t => (h w hw t).continuousAt
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun _ => B) (F' := fun w t => paramD f (w,t))
    (closedBall_mem_nhds z hr)
    ((hs.eventually_mem hz).mono fun w hw => (hc w hw).aestronglyMeasurable)
    ((hc z hz).intervalIntegrable _ _) (param_cont (hd z hz)).aestronglyMeasurable
    (.of_forall fun t ht w hw => hB _ ⟨hw,uIoc_subset_uIcc ht⟩) intervalIntegrable_const
    (.of_forall fun t _ w hw => (((h w (hsub hw) t).comp w
      (f := fun x => (x,t)) (by fun_prop)).differentiableAt (by simp)).hasFDerivAt)

private lemma param_c2 (hs : IsOpen s)
    (h : ∀ z ∈ s, ∀ t, ContDiffAt ℝ 2 f (z,t)) :
    ContDiffOn ℝ 2 (fun w => ∫ t in a..b, f (w,t)) s := by
  have h₁ w hw t := (h w hw t).of_le (show 1 ≤ _ by simp)
  have hd := paramD_cont (k := 1) h
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hs).mpr
    ⟨fun w hw => (param_deriv hs h₁ hw).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContDiffOn.congr ?_ (fun w hw => (param_deriv hs h₁ hw).fderiv)
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hs).mpr
    ⟨fun w hw => (param_deriv hs hd hw).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContDiffOn.congr ?_ (fun w hw => (param_deriv hs hd hw).fderiv)
  rw [contDiffOn_zero]
  exact param_integral_cont (fun _ hw => (paramD_cont (k := 0) hd _ hw.1 _).continuousAt.continuousWithinAt)

end

open ContinuousLinearMap in
lemma param_lap (hs : IsOpen s)
    (h : ∀ z ∈ s, ∀ t, ContDiffAt ℝ 2 f (z,t)) {z : ℂ} (hz : z ∈ s) :
    ContDiffAt ℝ 2 (fun w => ∫ t in a..b, f (w,t)) z ∧
    Continuous (fun t => Δ (fun w => f (w,t)) z) ∧
    Δ (fun w => ∫ t in a..b, f (w,t)) z = ∫ t in a..b, Δ (fun w => f (w,t)) z := by
  refine ⟨(param_c2 hs h).contDiffAt (hs.mem_nhds hz), ?_⟩
  let D := paramD (paramD f)
  have hd := paramD_cont (k := 1) h
  have hD : Continuous (fun t => D (z,t)) :=
    param_cont fun t => (paramD_cont (k := 0) hd z hz t).continuousAt
  let e := Complex.orthonormalBasisOneI
  let L (i : Fin 2) := (apply ℝ F (e i)).comp (apply ℝ (ℂ →L[ℝ] F) (e i))
  have aux (g : ℂ → F) : Δ g z = (L 0 + L 1) (fderiv ℝ (fderiv ℝ g) z) := by
    rw [coord e, Fin.sum_univ_two]; rfl
  have eq (t) : Δ (fun w => f (w,t)) z = (L 0 + L 1) (D (z,t)) := aux _
  simp only [eq]
  refine ⟨(L 0 + L 1).continuous.comp hD, ?_⟩
  have he : fderiv ℝ (fun w => ∫ t in a..b, f (w,t)) =ᶠ[𝓝 z]
      fun w => ∫ t in a..b, paramD f (w,t) :=
    (hs.eventually_mem hz).mono fun _ hw =>
      (param_deriv hs (fun w hw t => (h w hw t).of_le (by simp)) hw).fderiv
  rw [aux, he.fderiv_eq, (param_deriv hs hd hz).fderiv]
  exact ((L 0 + L 1).intervalIntegral_comp_comm (hD.intervalIntegrable (μ := volume) a b)).symm

end

private def turn (t : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := z * Complex.exp (t * Complex.I)
  invFun z := z * (Complex.exp (t * Complex.I))⁻¹
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := smul_mul_assoc _ _ _
  left_inv z := by simp
  right_inv z := by simp
  norm_map' z := by simp

variable {f : ℂ → ℝ} {c : ℂ} {r : ℝ}

lemma lap_isometry (T : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) (h : ContDiffAt ℝ 2 f (c + T z)) :
    Δ (fun w => f (c + T w)) z = Δ f (c + T z) := by
  let g w := c + T w
  let b := Complex.orthonormalBasisOneI
  change Δ (f ∘ g) z = _
  have dg : fderiv ℝ g = fun _ => T.toContinuousLinearEquiv.toContinuousLinearMap :=
    funext fun w => (T.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.const_add c).fderiv
  rw [comp b (g := g) h (by fun_prop), coord b (f := g), dg, coord (b.map T)]
  simp [g]

private def radial (f : ℂ → ℝ) (c z : ℂ) : ℝ :=
  ∫ t in 0..2 * π, f (c + turn t z)

private lemma radial_zero : radial f c 0 = 2 * π * f c := by simp [radial]

private lemma radial_eq (z : ℂ) :
    radial f c z = 2 * π * circleAverage f c ‖z‖ := by
  have he (t : ℝ) : circleMap c ‖z‖ (t + z.arg) = c + turn t z := by
    rw [add_comm t, circleMap, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc,
      Complex.norm_mul_exp_arg_mul_I]
    rfl
  simp_rw [circleAverage_eq_integral_add z.arg, he]
  rw [smul_eq_mul, mul_inv_cancel_left₀ (by positivity : (2*π) ≠ 0)]
  rfl

private lemma turn_contDiff : ContDiff ℝ 2 (fun p : ℂ × ℝ => c + turn p.2 p.1) := by
  change ContDiff ℝ 2 (fun p : ℂ × ℝ => c + p.1 * Complex.exp (Complex.ofRealCLM p.2 * Complex.I))
  fun_prop

private lemma radial_cont (h : ContinuousOn f (closedBall c r)) :
    ContinuousOn (radial f c) (closedBall 0 r) := by
  apply param_integral_cont (f := fun p => f (c + turn p.2 p.1))
  exact h.comp turn_contDiff.continuous.continuousOn
    (fun x hx => by simpa [mem_closedBall,dist_eq_norm] using hx.1)

private lemma radial_lap (h : ∀ z ∈ ball c r, Good f z) {z : ℂ} (hz : z ∈ ball 0 r) :
    Good (radial f c) z ∧ (Δ (radial f c) z = 0 → Δ f (c + z) = 0) := by
  let g (p : ℂ × ℝ) := f (c + turn p.2 p.1)
  have hf w (hw : w ∈ ball 0 r) (t : ℝ) : Good f (c + turn t w) :=
    h _ (by simpa [mem_ball,dist_eq_norm] using hw)
  have hg w (hw : w ∈ ball 0 r) t : ContDiffAt ℝ 2 g (w,t) :=
    (hf w hw t).smooth.comp (w,t) (f := fun p => c + turn p.2 p.1) turn_contDiff.contDiffAt
  obtain ⟨h₂,hc,hl⟩ := param_lap (a := 0) (b := 2*π) isOpen_ball hg hz
  change Δ (radial f c) z = _ at hl
  have eq (t : ℝ) : Δ (fun w => g (w,t)) z = Δ f (c + turn t z) :=
    lap_isometry (f := f) (c := c) (turn t) z (hf z hz t).smooth
  simp only [eq] at hc hl
  refine ⟨⟨h₂, ?_⟩, ?_⟩
  · rw [hl]
    exact intervalIntegral.integral_nonneg (by positivity) (fun t _ => (hf z hz t).nonneg)
  · have e : turn 0 z = z := by change z * Complex.exp ((0:ℝ) * Complex.I) = _; simp
    rw [hl, ← show c + turn 0 z = c + z by rw [e]]
    intro h0
    by_contra hn
    exact (intervalIntegral.integral_pos (by positivity : 0 < 2*π) hc.continuousOn (fun t _ =>
      (hf z hz t).nonneg) ⟨0, ⟨le_rfl, by positivity⟩, lt_of_le_of_ne' (hf z hz 0).nonneg hn⟩).ne' h0

private lemma radial_le (hc : ContinuousOn f (closedBall c r))
    (h : ∀ z ∈ ball c r, Good f z) {z : ℂ} (hz : z ∈ closedBall 0 r) :
    radial f c z ≤ 2 * π * circleAverage f c r := by
  by_cases hr : r = 0
  · rw [radial_eq, show ‖z‖ = r from ((show ‖z‖ ≤ r by simpa [mem_closedBall] using hz)).antisymm
      (by rw [hr]; exact norm_nonneg _)]
  refine maximum (isCompact_closedBall 0 r) (radial_cont hc) ?_ ?_ hz
  · intro w hw
    rw [interior_closedBall _ hr] at hw
    exact (radial_lap h hw).1
  · intro w hw
    rw [frontier_closedBall _ hr, mem_sphere, dist_zero_right] at hw
    rw [radial_eq, hw]

lemma submean (hr : 0 ≤ r) (hc : ContinuousOn f (closedBall c r))
    (h : ∀ z ∈ ball c r, Good f z) :
    f c ≤ circleAverage f c r :=
  le_of_mul_le_mul_left ((radial_zero (f := f) (c := c)).symm.le.trans
    (radial_le hc h (mem_closedBall_self hr))) (by positivity)

lemma submean_eq (hc : ContinuousOn f (closedBall c r))
    (h : ∀ z ∈ ball c r, Good f z) (he : f c = circleAverage f c r)
    {y : ℂ} (hy : y ∈ ball c r) : Δ f y = 0 := by
  obtain ⟨z,rfl⟩ : ∃ z, y = c + z := ⟨_, (add_sub_cancel c y).symm⟩
  have hz : z ∈ ball 0 r := by simpa [mem_ball,dist_eq_norm] using hy
  obtain ⟨hg,hg'⟩ := radial_lap h hz
  refine hg' ((nonpos ?_ hg.smooth).antisymm hg.nonneg)
  have hn : ‖z‖ ≤ r := by simpa [mem_closedBall] using ball_subset_closedBall hz
  have hl := submean (norm_nonneg z) (hc.mono (closedBall_subset_closedBall hn))
    (fun w hw => h w (ball_subset_ball hn hw))
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  refine (radial_le hc h (ball_subset_closedBall hw)).trans ?_
  rw [radial_eq, ← he]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

open ContinuousLinearMap in
lemma lap_analyticAt (h : AnalyticAt ℝ f c) : AnalyticAt ℝ (Δ f) c := by
  let e := Complex.orthonormalBasisOneI
  let L (i : Fin 2) := (apply ℝ ℝ (e i)).comp (apply ℝ (ℂ →L[ℝ] ℝ) (e i))
  have eq : Δ f = (L 0 + L 1) ∘ fderiv ℝ (fderiv ℝ f) := by
    funext
    rw [coord e, Fin.sum_univ_two]
    rfl
  rw [eq]
  exact ((L 0 + L 1).analyticAt _).comp h.fderiv.fderiv

lemma analytic_submean {U : Set ℂ} (hp : IsPreconnected U)
    (ha : AnalyticOnNhd ℝ f U) (hl : ∀ z ∈ U, 0 ≤ Δ f z)
    (hr : 0 < r) (hU : closedBall c r ⊆ U) :
    f c ≤ circleAverage f c r ∧
    (f c = circleAverage f c r → ∀ z ∈ U, Δ f z = 0) := by
  have hc := ha.continuousOn.mono hU
  have hg z (hz : z ∈ ball c r) : Good f z :=
    have h := hU (ball_subset_closedBall hz)
    ⟨(ha z h).contDiffAt, hl z h⟩
  refine ⟨submean hr.le hc hg, fun he _ hz => ?_⟩
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun z hz => lap_analyticAt (ha z hz)) hp (hU (mem_closedBall_self hr.le))
    ((eventually_mem_set.mpr (ball_mem_nhds c hr)).mono (fun _ => submean_eq hc hg he)) hz

end Lap

namespace HarmonicMetric
open scoped ComplexOrder
open Laplacian Metric

variable {𝕜 : Type*} [RCLike 𝕜]

def logE (x : n → 𝕜) (M : Matrix n n 𝕜) := Real.log (1 + energy x M)

lemma logE_nonneg (x : n → 𝕜) {M : Matrix n n 𝕜} (h : M.PosSemidef) :
    0 ≤ logE x M :=
  Real.log_nonneg (le_add_of_nonneg_right (energy_nonneg x h))

lemma logE_analyticAt (x : n → 𝕜) {M : Matrix n n 𝕜} (h : M.PosSemidef) :
    AnalyticAt ℝ (logE x) M := by
  have hp : 0 < 1 + energy x M :=
    add_pos_of_pos_of_nonneg one_pos (energy_nonneg x h)
  have ha : AnalyticAt ℝ Real.log (1 + energy x M) := analyticAt_id.log hp
  exact ha.comp (f := fun Y => 1 + energy x Y)
    (analyticAt_const.add ((energy x).analyticAt M))

lemma logE_submean (x : n → 𝕜) {U : Set ℂ} (ho : IsOpen U) (hp : IsPreconnected U)
    {M : ℂ → Matrix n n 𝕜} {A : ℂ → ℂ → Matrix n n 𝕜}
    (ha : AnalyticOnNhd ℝ M U) (hM : ∀ z ∈ U, (M z).PosSemidef)
    (hc : ∀ z ∈ U, Connection M (A z) z)
    {r : ℝ} {c : ℂ} (hr : 0 < r) (hu : closedBall c r ⊆ U) :
    let f z := logE x (M z)
    f c ≤ Real.circleAverage f c r ∧
      (f c = Real.circleAverage f c r → ∀ z ∈ U, ∀ t, M z *ᵥ (A z t *ᵥ x) = 0) := by
  intro f
  have hf : AnalyticOnNhd ℝ f U :=
    fun z hz => (logE_analyticAt x (hM z hz)).comp (ha z hz)
  have hv z hz := (hc z hz).lap_log_energy ((ho.eventually_mem hz).mono hM) x
  obtain ⟨hl,he⟩ := Lap.analytic_submean hp hf (fun z hz => (hv z hz).2.1) hr hu
  refine ⟨hl, fun h z hz t => ?_⟩
  obtain ⟨h₁,h₂⟩ := (hv z hz).2.2 (he h z hz)
  rw [mulVec_mulVec, ← (hc z hz).deriv,
    show t = t.re • (1 : ℂ) + t.im • Complex.I by simp [Complex.real_smul],
    map_add, map_smul, map_smul, (hc z hz).deriv, (hc z hz).deriv]
  simp [add_mulVec, smul_mulVec, ← mulVec_mulVec, h₁, h₂]

lemma logE_mulVec (x : n → 𝕜) (A : Matrix m n 𝕜) (M : Matrix m m 𝕜) :
    logE (A *ᵥ x) M = logE x (Aᴴ * M * A) := by
  simp [logE, energy_apply, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]

lemma logE_congr {x y : n → 𝕜} {M : Matrix n n 𝕜}
    (hm : M.IsHermitian) (h : M *ᵥ x = M *ᵥ y) :
    logE x M = logE y M := by
  rw [logE, logE, energy_apply, energy_apply, h, dotProduct_mulVec, dotProduct_mulVec]
  have he := congrArg star h
  rw [star_mulVec, star_mulVec, hm.eq] at he
  rw [he]

lemma logE_growth (x : n → 𝕜) (C : ℝ) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ T : ℝ, 1 ≤ T → ∀ M : Matrix n n 𝕜, M.PosSemidef → ‖M‖ ≤ C * T ^ k →
        logE x M ≤ D * (1 + Real.log T) := by
  let B := 1 + |(energy x).opNorm| * |C|
  have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨Real.log B + k, add_nonneg (Real.log_nonneg hb) (by positivity),
    fun T ht M hm h => ?_⟩
  have hv : energy x M ≤ |(energy x).opNorm| * (|C| * T ^ k) :=
    (le_abs_self _).trans ((energy x).le_of_opNorm_le_of_le (le_abs_self _)
      (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _))))
  calc
    _ ≤ Real.log (B * T ^ k) := by
      refine Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (energy_nonneg x hm)) ?_
      dsimp only [B]
      rw [add_mul, one_mul, mul_assoc]
      exact add_le_add (one_le_pow₀ ht) hv
    _ ≤ _ := by
      rw [Real.log_mul (by linarith) (pow_ne_zero _ (by linarith)), Real.log_pow]
      linarith only [mul_nonneg (Real.log_nonneg hb) (Real.log_nonneg ht),
        show 0 ≤ (k : ℝ) by positivity]

end HarmonicMetric
end OAI.NumberTheory.Transcendence
