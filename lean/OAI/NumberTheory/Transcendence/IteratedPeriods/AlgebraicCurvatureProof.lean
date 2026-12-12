module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.DiskDetection
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicCurvature
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.Analysis.FlatConnection
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
import OAI.NumberTheory.Transcendence.Curves.Conn.Wire
import OAI.NumberTheory.Transcendence.Shared.Smooth

/-!
# Flatness from horizontal comparison

A continuous comparison satisfying the horizontal equation along analytic disks
is analytic in local coordinates. Flatness in those coordinates then detects
vanishing curvature in the tensor square of algebraic differentials.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Filter _root_.Topology TensorProduct KaehlerDifferential Curves
open OAI.Analysis OAI.Analysis.MatrixConnection OAI.NumberTheory.Transcendence.MatrixAnalytic
open scoped Matrix Matrix.Norms.Elementwise

/-! ## Tensor algebra

Conventions & computations as in Curves.Conn.Wire, generalizing slightly.
-/

section

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra A B]

private def exteriorDerivativeTensor (K : Type*) [CommRing K] [Algebra K A] (l : List (A × A)) :
    Ω[A⁄K] ⊗[A] Ω[A⁄K] :=
  (l.map fun p => alternatingTensor (D K A p.1) (D K A p.2)).sum

private def pairDifferentials (f f' : Ω[A⁄K] →ₗ[A] B) : Ω[A⁄K] ⊗[A] Ω[A⁄K] →ₗ[A] B :=
  (LinearMap.mul' A B).comp (TensorProduct.map f f')

private theorem pairDifferentials_alternatingTensor (f f' : Ω[A⁄K] →ₗ[A] B) (a b : Ω[A⁄K]) :
    pairDifferentials f f' (alternatingTensor a b) = f a * f' b - f' a * f b := by
  simp [pairDifferentials, alternatingTensor, mul_comm]

end

section

variable {K A T n E : Type*} [Field K] [Algebra K ℂ]
  [CommRing A] [Algebra K A] [TopologicalSpace T] [Fintype n]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {x : T → AffineComplexPoint K A} {C : T → Matrix n n ℂ} {ω : Matrix n n Ω[A⁄K]}
  {g : E → T} {y : E}

/-! ## Analytic parameterizations -/

@[expose] public def IsAnalyticCoordinateParametrization (x : T → AffineComplexPoint K A) (g : E → T) (z : E) : Prop :=
  ∀ᶠ y in 𝓝 z, ContinuousAt g y ∧ ∀ a, AnalyticAt ℂ (fun w => x (g w) a) y

private theorem IsAnalyticCoordinateParametrization.eventually (h : IsAnalyticCoordinateParametrization x g y) : ∀ᶠ z in 𝓝 y, IsAnalyticCoordinateParametrization x g z :=
  eventually_eventually_nhds.mpr h

private def IsAnalyticCoordinateParametrization.lineDisk (h : IsAnalyticCoordinateParametrization x g y) (v : E) : AnalyticDisk K A where
  point s := x (g (y + s • v))
  analytic a := (h.self_of_nhds.2 a).comp_of_eq
    (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (by simp)

private theorem IsAnalyticCoordinateParametrization.lineDisk_contract_D (h : IsAnalyticCoordinateParametrization x g y) (v : E) (a : A) :
    (h.lineDisk v).contractDifferential (D K A a) = fderiv ℂ (fun w => x (g w) a) y v :=
  ((h.lineDisk v).hasDerivAt_contractDifferential _).unique
    ((h.self_of_nhds.2 a).differentiableAt.hasFDerivAt.hasLineDerivAt _)

private theorem IsHorizontalOnDisks.line (hh : IsHorizontalOnDisks x C ω) (h : IsAnalyticCoordinateParametrization x g y) (v : E) :
    HasLineDerivAt ℂ (C ∘ g) (-(ω.map (h.lineDisk v).contractDifferential * C (g y))) y v := by
  have ht : ContinuousAt (fun s : ℂ => g (y + s • v)) 0 :=
    ContinuousAt.comp (g := g) (by simpa using h.self_of_nhds.1) (by fun_prop)
  have hr := hh (h.lineDisk v) _ ht (Eventually.of_forall fun _ => rfl)
  simp only [zero_smul, add_zero] at hr
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hr i)

variable [FiniteDimensional ℂ E]

public theorem IsHorizontalOnDisks.analyticAt (hh : IsHorizontalOnDisks x C ω) (h : IsAnalyticCoordinateParametrization x g y) (hC : Continuous C) :
    AnalyticAt ℂ (C ∘ g) y := by
  apply OAI.NumberTheory.Transcendence.Analytic.analyticAt_of_lines
  filter_upwards [h.eventually] with _ hy using
    ⟨hC.continuousAt.comp hy.self_of_nhds.1, fun v => (hh.line hy v).lineDifferentiableAt⟩

variable [DecidableEq n]

private theorem IsHorizontalOnDisks.connection_eq_contract (hh : IsHorizontalOnDisks x C ω) (h : IsAnalyticCoordinateParametrization x g y) (hC : Continuous C)
    (inv : ∀ t, IsUnit (C t)) (v : E) :
    connection (C ∘ g) y v = ω.map (h.lineDisk v).contractDifferential := by
  have u : IsUnit ((C ∘ g) y) := inv _
  apply u.mul_left_inj.mp
  rw [connection_mul_eq_neg u, neg_eq_iff_eq_neg]
  exact ((hh.analyticAt h hC).differentiableAt.hasFDerivAt.hasLineDerivAt v).unique
    (hh.line h v)

/-! ## Alternating derivatives of pulled-back 1-forms -/

omit [FiniteDimensional ℂ E] in
private theorem alternating_secondDerivatives (a b : E → ℂ) (ha : AnalyticAt ℂ a y) (hb : AnalyticAt ℂ b y)
    (u v : E) :
    let p := fun w z => a z * fderiv ℂ b z w
    (∀ w, DifferentiableAt ℂ (p w) y) ∧
    fderiv ℂ (p v) y u - fderiv ℂ (p u) y v =
      fderiv ℂ a y u * fderiv ℂ b y v - fderiv ℂ a y v * fderiv ℂ b y u := by
  intro p
  have hd (w : E) := ha.differentiableAt.hasFDerivAt.mul
    ((ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp y hb.fderiv.differentiableAt.hasFDerivAt)
  refine ⟨fun w => (hd w).differentiableAt, ?_⟩
  have eq (u v : E) :
      fderiv ℂ (p v) y u =
        a y * fderiv ℂ (fderiv ℂ b) y u v + fderiv ℂ b y v * fderiv ℂ a y u :=
    DFunLike.congr_fun (hd v).fderiv u
  rw [eq, eq, hb.contDiffAt.isSymmSndFDerivAt_of_omega.eq u v]
  ring

omit [FiniteDimensional ℂ E] in
private theorem IsAnalyticCoordinateParametrization.exteriorDerivative_pullback (h : IsAnalyticCoordinateParametrization x g y)
    (f f' : Ω[A⁄K] →ₗ[A] A) (u v : E)
    (hu : ∀ a, (h.lineDisk u).contractDifferential a = x (g y) (f a))
    (hv : ∀ a, (h.lineDisk v).contractDifferential a = x (g y) (f' a))
    (l : List (A × A)) :
    ∃ p : E → E → ℂ,
      (∀ w, DifferentiableAt ℂ (p w) y) ∧
      (∀ w z (hz : IsAnalyticCoordinateParametrization x g z), p w z = (hz.lineDisk w).contractDifferential (omegaExpr K l)) ∧
      fderiv ℂ (p v) y u - fderiv ℂ (p u) y v =
        x (g y) (pairDifferentials f f' (exteriorDerivativeTensor K l)) := by
  induction l with
  | nil =>
    refine ⟨fun _ _ => 0, fun _ => differentiableAt_const _, ?_, by simp [exteriorDerivativeTensor]⟩
    intro w z hz
    change 0 = (hz.lineDisk w).contractDifferential 0
    exact ((hz.lineDisk w).contractDifferential.map_zero).symm
  | cons ab l ih =>
    obtain ⟨a,b⟩ := ab
    obtain ⟨p, hp, ep, cp⟩ := ih
    let q (w z : E) := x (g z) a * fderiv ℂ (fun z => x (g z) b) z w
    obtain ⟨hq,cq⟩ := alternating_secondDerivatives _ _ (h.self_of_nhds.2 a) (h.self_of_nhds.2 b) u v
    refine ⟨fun w => q w + p w, fun w => (hq w).add (hp w), ?_, ?_⟩
    · intro w z hz
      change q w z + p w z = (hz.lineDisk w).contractDifferential (a • D K A b + omegaExpr K l)
      rw [ep w z hz, map_add, LinearMap.map_smulₛₗ, IsAnalyticCoordinateParametrization.lineDisk_contract_D]
      simp [IsAnalyticCoordinateParametrization.lineDisk, q]
    · change (fderiv ℂ (q v + p v) y) u - (fderiv ℂ (q u + p u) y) v =
        x (g y) (pairDifferentials f f' (alternatingTensor (D K A a) (D K A b) + exteriorDerivativeTensor K l))
      change ∀ w, DifferentiableAt ℂ (q w) y at hq
      rw [fderiv_add (hq _) (hp _), fderiv_add (hq _) (hp _), map_add, map_add,
        add_apply, add_apply, add_sub_add_comm, cp, cq, pairDifferentials_alternatingTensor, map_sub, map_mul, map_mul,
        ← hu, ← hv, ← hv, ← hu, h.lineDisk_contract_D, h.lineDisk_contract_D, h.lineDisk_contract_D, h.lineDisk_contract_D]

private theorem IsHorizontalOnDisks.curvature_at_point_eq_zero
    (hh : IsHorizontalOnDisks x C ω) (hC : Continuous C) (inv : ∀ t, IsUnit (C t))
    (h : IsAnalyticCoordinateParametrization x g y)
    (f f' : Ω[A⁄K] →ₗ[A] A) (u v : E)
    (hu : ∀ a, (h.lineDisk u).contractDifferential a = x (g y) (f a))
    (hv : ∀ a, (h.lineDisk v).contractDifferential a = x (g y) (f' a))
    (i j : n) (l : List (A × A)) (hl : omegaExpr K l = ω i j) :
    x (g y) (pairDifferentials f f' (exteriorDerivativeTensor K l + ∑ k, alternatingTensor (ω i k) (ω k j))) = 0 := by
  let M (w z : E) := connection (C ∘ g) z w
  have hc := hh.analyticAt h hC
  have hi := inv (g y)
  rw [map_add, map_add]
  have prod :
      x (g y) (pairDifferentials f f' (∑ k, alternatingTensor (ω i k) (ω k j))) =
      (M u y * M v y) i j - (M v y * M u y) i j := by
    simp only [M, hh.connection_eq_contract h hC inv, Matrix.mul_apply, Matrix.map_apply, map_sum, pairDifferentials_alternatingTensor,
      map_sub, map_mul, hu, hv, Finset.sum_sub_distrib]
  obtain ⟨p, -, ep, cp⟩ := h.exteriorDerivative_pullback f f' u v hu hv l
  have dp (w w' : E) : fderiv ℂ (p w) y w' = fderiv ℂ (M w) y w' i j := by
    have eq : p w =ᶠ[𝓝 y] (fun z => M w z i j) :=
      h.eventually.mono fun z hz => by rw [ep w z hz, hl]; simp [M, hh.connection_eq_contract hz hC inv]
    rw [eq.fderiv_eq]
    exact fderiv_fun_matrix_entry_apply
      (analytic_connection_apply hc hi w).differentiableAt ..
  rw [prod, ← cp, dp, dp, ← add_sub_add_comm]
  exact sub_eq_zero.mpr (Matrix.ext_iff.mpr (connection_flat hc hi u v) i j)

/-! ## Detection in slices -/

section

variable {ι : Type*} [Fintype ι] [Algebra.Smooth K A]
  {a : ι → A} {p : AffineComplexPoint K A} {r : (ι → ℂ) → T}

public structure RetractionParam
    (x : T → AffineComplexPoint K A) (a : ι → A) (p : AffineComplexPoint K A) (r : (ι → ℂ) → T) :
    Prop where
  param : IsAnalyticCoordinateParametrization x r (p ∘ a)
  section_pts : ∀ᶠ z in 𝓝 (p ∘ a),
    ∀ q : AffineComplexPoint K A, q ∘ a = z → x (r z) = q

private theorem RetractionParam.lift
    (h : RetractionParam x a p r) (f : Ω[A⁄K] →ₗ[A] A) :
    ∃ u, ∀ b, (h.param.lineDisk u).contractDifferential b = p (f b) := by
  let v : PointTangent p :=
    .mk (fun a => p (f (D K A a))) (by simp) (by simp [Derivation.leibniz]) (by simp)
  obtain ⟨γ,x0,v0⟩ := exists_analyticDisk p v
  let u := γ.velocity ∘ a
  have vel : HasDerivAt (fun z => γ.point z ∘ a) u 0 :=
    hasDerivAt_pi.mpr fun _ => γ.hasDerivAt_velocity _
  refine ⟨u, fun b => ?_⟩
  induction b using omega_induction with
  | add l r hl hr => rw [map_add, map_add, map_add, hl, hr]
  | term c d =>
    have p₀ : (h.param.lineDisk u).point 0 = p := by
      simpa [IsAnalyticCoordinateParametrization.lineDisk] using h.section_pts.self_of_nhds p rfl
    have vel' := (h.param.self_of_nhds.2 d).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 vel (by rw [x0])
    have e : (h.param.lineDisk u).contractDifferential (D K A d) = p (f (D K A d)) := by
      rw [h.param.lineDisk_contract_D]
      refine Eq.trans (vel'.unique ((γ.hasDerivAt_velocity d).congr_of_eventuallyEq ?_)) (v0 d)
      have tend := vel.continuousAt.tendsto
      rw [x0] at tend
      filter_upwards [tend.eventually h.section_pts] with z hz
      simp [hz _ rfl]
    rw [LinearMap.map_smulₛₗ, map_smul, e]
    simp [p₀]

end

end

section

variable {K A : Type} {T n ι : Type*} [Field K] [Algebra K ℂ]
  [CommRing A] [Algebra K A] [Algebra.Smooth K A]
  [TopologicalSpace T] [Fintype n] [DecidableEq n] [Fintype ι]
  {x : T → AffineComplexPoint K A} {C : T → Matrix n n ℂ} {ω : Matrix n n Ω[A⁄K]}

/-- Algebraic integrability from horizontal comparison and charts. -/
public theorem IsHorizontalOnDisks.zeroCurvature
    (hh : IsHorizontalOnDisks x C ω) (hC : Continuous C) (inv : ∀ t, IsUnit (C t))
    (a : ι → A) (ha : ∀ p, ∃ r, RetractionParam x a p r) :
    ZeroCurvature K A ω := by
  refine ⟨fun _ _ => exists_omegaExpr _, fun i j l hl => ?_⟩
  have _ := isReduced_of_smooth K A
  apply Conn.tensor_zero_test
  intro f f'
  apply IsNilpotent.eq_zero
  apply isNilpotent_of_forall_complexPoint_eq_zero (K := K)
  intro p
  obtain ⟨r, hr⟩ := ha p
  obtain ⟨u, hu⟩ := hr.lift f
  obtain ⟨v, hv⟩ := hr.lift f'
  rw [← hr.section_pts.self_of_nhds p rfl]
  apply hh.curvature_at_point_eq_zero hC inv hr.param f f' u v _ _ i j l hl
  · rwa [hr.section_pts.self_of_nhds p rfl]
  · rwa [hr.section_pts.self_of_nhds p rfl]

end

/-! ## Commutation consequence

Also as in Curves.Conn.Wire. Here we compute directly along
derivations of a base change.
-/

variable {K A B n : Type*} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra A B] [Algebra K B] [IsScalarTower K A B] [Fintype n]
  {ω : Matrix n n Ω[A⁄K]}

private def evaluateOnBaseDerivation (δ : Derivation K B B) : Ω[A⁄K] →ₗ[A] B :=
  (δ.liftKaehlerDifferential.restrictScalars A).comp (KaehlerDifferential.map K K A B)

private theorem evaluateOnBaseDerivation_D (δ : Derivation K B B) (a : A) :
    evaluateOnBaseDerivation δ (D K A a) = δ (algebraMap A B a) := by
  simp [evaluateOnBaseDerivation]

variable {δ η : Derivation K B B}

private theorem pairDifferentials_exteriorDerivativeTensor (comm : Function.Commute δ η) (l : List (A × A)) :
    pairDifferentials (evaluateOnBaseDerivation δ) (evaluateOnBaseDerivation η) (exteriorDerivativeTensor K l) =
      δ (evaluateOnBaseDerivation η (omegaExpr K l)) - η (evaluateOnBaseDerivation δ (omegaExpr K l)) := by
  unfold exteriorDerivativeTensor omegaExpr
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih, pairDifferentials_alternatingTensor, map_smul,
      evaluateOnBaseDerivation_D, Algebra.smul_def (R := A), Derivation.leibniz, smul_eq_mul]
    rw [comm]
    ring

private theorem connectionMatrices_commute (h : ZeroCurvature K A ω) (comm : Function.Commute δ η) :
    (ω.map (evaluateOnBaseDerivation η)).map δ + ω.map (evaluateOnBaseDerivation δ) * ω.map (evaluateOnBaseDerivation η) =
    (ω.map (evaluateOnBaseDerivation δ)).map η + ω.map (evaluateOnBaseDerivation η) * ω.map (evaluateOnBaseDerivation δ) := by
  ext i j
  obtain ⟨l,hl⟩ := exists_omegaExpr (ω i j)
  have z : exteriorDerivativeTensor K l + ∑ k, alternatingTensor (ω i k) (ω k j) = 0 :=
    h.flat i j l hl
  replace z := congrArg (pairDifferentials (evaluateOnBaseDerivation δ) (evaluateOnBaseDerivation η)) z
  rw [map_zero, map_add, pairDifferentials_exteriorDerivativeTensor comm, hl, map_sum] at z
  simp only [pairDifferentials_alternatingTensor, Finset.sum_sub_distrib, ← add_sub_add_comm, sub_eq_zero] at z
  simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply] using z

private theorem derivation_mulVec (δ : Derivation K B B) (y x : n → B) (m : Matrix n n B) :
    δ ∘ (y + m *ᵥ x) =
    δ ∘ y + (m *ᵥ (δ ∘ x) + (m.map δ) *ᵥ x) := by
  funext i
  simp only [Function.comp_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    map_add, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Matrix.map_apply]
  simp [mul_comm]

/-- Along commuting derivations on a base change, the covariant
derivatives commute. -/
public theorem ZeroCurvature.along_commutes
    (h : ZeroCurvature K A ω) (comm : Function.Commute δ η) :
    Function.Commute
      (fun v => δ ∘ v +
        ω.map (δ.liftKaehlerDifferential ∘ KaehlerDifferential.map K K A B) *ᵥ v)
      (fun v => η ∘ v +
        ω.map (η.liftKaehlerDifferential ∘ KaehlerDifferential.map K K A B) *ᵥ v) := by
  change Function.Commute
    (fun v => δ ∘ v + ω.map (evaluateOnBaseDerivation δ) *ᵥ v)
    (fun v => η ∘ v + ω.map (evaluateOnBaseDerivation η) *ᵥ v)
  intro v
  simp only [derivation_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [show δ ∘ (η ∘ v) = η ∘ (δ ∘ v) from funext fun i => comm (v i)]
  have d := congrArg (· *ᵥ v) (connectionMatrices_commute h comm)
  simp only [Matrix.add_mulVec] at d
  rw [← sub_eq_zero]
  convert sub_eq_zero.mpr d using 1
  abel

end OAI.NumberTheory.Transcendence.IteratedPeriods
