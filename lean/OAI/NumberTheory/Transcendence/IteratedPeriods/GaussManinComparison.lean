module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.DeRhamBundles
import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinLines
import OAI.Analysis.MatrixCalculus
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Reconstructing the Gauss–Manin connection

The period derivatives at a generic complex point determine the
connection uniquely. Symmetry of the second derivative gives flatness,
and differentiation of the inverse comparison gives the frame matrix.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Filter AlgebraicGeometry CategoryTheory Geo Module Matrix MatrixAnalytic LogFam GaussManinLines
open OAI.Analysis
open scoped Topology Matrix.Norms.Elementwise

variable {ι n : Type} {B : RationalPrincipalOpen ι}

lemma leibniz_of_coordinate {M : Type} [AddCommGroup M] [Module B.R M]
    (f : M →+ M) (d : Derivation ℚ B.R B.R)
    (t : ∀ i s, f (B.coordinate i • s) = d (B.coordinate i) • s + B.coordinate i • f s)
    (a : B.R) (s : M) :
    f (a • s) = d a • s + a • f s := by
  have poly (p : MvPolynomial ι ℚ) (x : M) :
      f (algebraMap _ B.R p • x) =
        d (algebraMap _ _ p) • x + algebraMap _ B.R p • f x := by
    induction p using MvPolynomial.induction_on generalizing x with
    | C c =>
      let := Module.compHom M (algebraMap ℚ B.R)
      rw [show MvPolynomial.C c = algebraMap _ (MvPolynomial ι ℚ) c from rfl,
        ← IsScalarTower.algebraMap_apply, d.map_algebraMap, zero_smul, zero_add]
      exact map_rat_smul _ c _
    | add p q h g =>
      rw [map_add,add_smul,map_add,h,g,map_add,add_smul,add_smul]
      abel
    | mul_X p i h =>
      rw [map_mul, ← RationalPrincipalOpen.coordinate, mul_smul, h, t, d.leibniz,
        smul_add, add_smul, smul_eq_mul, smul_eq_mul]
      simp only [← mul_smul]
      rw [mul_comm (B.coordinate i)]
      abel
  obtain ⟨⟨p,u⟩,e⟩ := IsLocalization.surj (Submonoid.powers B.poly) a
  rw [mul_comm] at e
  have h := poly p s
  rw [← e, mul_smul, poly u, d.leibniz] at h
  apply (IsLocalization.map_units B.R u).smul_left_cancel.mp
  refine add_left_cancel (h.trans ?_)
  simp only [smul_eq_mul, smul_add, add_smul, ← mul_smul]
  rw [mul_comm a]
  abel

variable [Fintype ι] {X : CohomologyFamily B} {D : ι → X.HN →+ X.HN}

section

variable (g : IsGaussManin X D) [Fintype n] {U : Set (ι → ℂ)} (p : X.Patch n U) (x : U)
  [DecidableEq ι]
include g

lemma fderiv_sectionPeriods_coordinate (i s) :
    fderiv ℂ (p.sectionPeriods s) x.val (Pi.single i 1) =
        X.periodCoordinates (p.b x) (D i s) := by
  rw [g.deriv]
  simp [Pi.single_apply]

lemma fderiv_fderiv_sectionPeriods_coordinates (i j s) :
    fderiv ℂ (fderiv ℂ (p.sectionPeriods s)) x.val (Pi.single i 1) (Pi.single j 1) =
        X.periodCoordinates (p.b x) (D i (D j s)) := by
  have ev : (fun y => fderiv ℂ (p.sectionPeriods s) y (Pi.single j 1)) =ᶠ[𝓝 x.val]
      p.sectionPeriods (D j s) := by
    filter_upwards [p.isOpen.eventually_mem x.property] with y hy
    exact (fderiv_sectionPeriods_coordinate g p ⟨y,hy⟩ j s).trans (sectionPeriods_apply ..).symm
  rw [← fderiv_sectionPeriods_coordinate g, ← ev.fderiv_eq, fderiv_clm_apply
    (g.analytic p s _ x.property |>.fderiv.differentiableAt)
    (differentiableAt_const _)]
  simp

end

variable (cal : FamilyCalibration)
include cal

section

variable [Mixed] [EvalFacts]

lemma eq_of_periodCoordinates_eq {s t : X.HN}
    (h : ∀ {m : Type} [Fintype m] {U} (p : X.Patch m U) (x : U),
      X.periodCoordinates (p.b x) s = X.periodCoordinates (p.b x) t) : s = t := by
  obtain ⟨x,hx⟩ := FiberRank.exists_injective_evaluation B
  obtain ⟨m,b,-⟩ := (cal X).rank x
  obtain ⟨U,mx,p,-⟩ := X.exists_patch x b
  exact X.period_injective hx (by
    simpa only [X.vec_periodCoordinates cal] using! congrArg (X.vec (p.b ⟨_,mx⟩)) (h p ⟨_,mx⟩))

variable (g : IsGaussManin X D)
include g

public lemma eq_of_gaussManin {D'} (g' : IsGaussManin X D') : D = D' := by
  classical
  exact funext fun i => AddMonoidHom.ext fun s =>
    eq_of_periodCoordinates_eq cal (fun p x => (fderiv_sectionPeriods_coordinate g p x i s).symm.trans (fderiv_sectionPeriods_coordinate g' p x i s))

public lemma gaussManin_commutes (i j s) : D i (D j s) = D j (D i s) := by
  classical
  refine eq_of_periodCoordinates_eq cal (fun p x => ?_)
  rw [← fderiv_fderiv_sectionPeriods_coordinates g, ← fderiv_fderiv_sectionPeriods_coordinates g]
  exact ((g.analytic p s _ x.property).contDiffAt.isSymmSndFDerivAt le_top).eq _ _

public lemma gaussManin_leibniz (i a s) :
    D i (a • s) = B.partialDerivative i a • s + a • D i s := by
  classical
  refine leibniz_of_coordinate _ _ (fun j t => eq_of_periodCoordinates_eq cal (fun p x => ?_)) a s
  have e : p.sectionPeriods (B.coordinate j • t) = fun y => y j • p.sectionPeriods t y := by
    funext y; unfold CohomologyFamily.Patch.sectionPeriods; split
    · rw [map_smulₛₗ, RationalPrincipalOpen.evaluate_coordinate]; rfl
    · simp
  rw [← fderiv_sectionPeriods_coordinate g, e, fderiv_fun_smul (differentiableAt_apply j _)
      (g.analytic p t _ x.property).differentiableAt, (hasFDerivAt_apply j _).fderiv]
  by_cases h : j = i <;>
    simp [fderiv_sectionPeriods_coordinate g, sectionPeriods_apply, RationalPrincipalOpen.partialDerivative_coordinate, CohomologyFamily.Patch.inc, CohomologyFamily.incl, h]
  exact add_comm ..

end

variable [DecidableEq n] [Fintype n] (e : X.Frame n)

lemma eq_of_isConnection {A A'} (c : IsConnection X e A) (c' : IsConnection X e A') : A = A' := by
  classical
  obtain ⟨x,hx⟩ := FiberRank.exists_injective_evaluation B
  obtain ⟨b,-⟩ := ((cal X).well n).exists_integral e x
  obtain ⟨U,mx,p,-⟩ := X.exists_patch x b
  let y : U := ⟨_,mx⟩
  funext i
  have eq := (X.comparison e (p.b y)).isUnit.mul_right_cancel
    (neg_injective ((c p y (Pi.single i 1)).symm.trans (c' p y _)))
  simp [Pi.single_apply] at eq
  ext j k
  exact hx (congrArg (fun m => m j k) eq)

def connectionMatrix (d : ι → X.HN →+ X.HN) (i : ι) : Matrix n n B.R :=
  Matrix.of fun j k => e.repr (d i (e k)) j

section

variable {U : Set (ι → ℂ)} (p : X.Patch n U)

def inverseComparison (y) := ((p.comparisonFamily e).comparison y)⁻¹.val

lemma inverseComparison_eventually_eq_sectionPeriods (x : U) (j k) :
    (fun y => inverseComparison e p y j k) =ᶠ[𝓝 x.val] fun y => p.sectionPeriods (e k) y j := by
  filter_upwards [p.isOpen.eventually_mem x.property] with y hy
  let z : U := ⟨y,hy⟩
  rw [inverseComparison, show y = z.val from rfl, p.comparisonFamily_comparison, sectionPeriods_apply, X.periodCoordinates_frame cal]

variable (g : IsGaussManin X D)
include g

lemma analyticAt_inverseComparison (x : U) : AnalyticAt ℂ (inverseComparison e p) x.val :=
  analyticAt_matrix_iff.mpr fun j k =>
    (analyticAt_pi_iff.mp (g.analytic p (e k) _ x.property) j).congr (inverseComparison_eventually_eq_sectionPeriods cal e p x j k).symm

lemma fderiv_inverseComparison (x : U) (v) :
    fderiv ℂ (inverseComparison e p) x.val v =
      inverseComparison e p x.val * ∑ i, v i • (connectionMatrix e D i).map (B.evaluate (p.inc x)) := by
  ext j k
  rw [← fderiv_fun_matrix_entry_apply (analyticAt_inverseComparison cal e p g x).differentiableAt,
    (inverseComparison_eventually_eq_sectionPeriods cal e p x j k).fderiv_eq,
    fderiv_apply (g.analytic p _ _ x.property).differentiableAt]
  change fderiv ℂ (p.sectionPeriods (e k)) x.val v j = _
  rw [g.deriv, Finset.sum_apply, Matrix.mul_sum,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, X.periodCoordinates_eq_mulVec cal _ e, Matrix.mul_smul, Matrix.smul_apply, inverseComparison, p.comparisonFamily_comparison]
  rfl

omit [Fintype ι] cal g in
lemma inv_inverseComparison (y) : (inverseComparison e p y)⁻¹ = ((p.comparisonFamily e).comparison y).val := by
  rw [inverseComparison, ← GeneralLinearGroup.coe_inv, inv_inv]

public theorem analyticOnNhd_comparison :
    AnalyticOnNhd ℂ (fun y => ((p.comparisonFamily e).comparison y).val) U := by
  intro x hx
  simp_rw [← inv_inverseComparison]
  exact (analyticAt_inverseComparison cal e p g ⟨x,hx⟩).matrix_inv (Units.isUnit _)

end

lemma isConnection_connectionMatrix (g : IsGaussManin X D) : IsConnection X e (connectionMatrix e D) := by
  intro U p x v
  rw [← funext (inv_inverseComparison e p), fderiv_fun_matrix_inv_apply
    (analyticAt_inverseComparison cal e p g x).differentiableAt (Units.isUnit _),
    fderiv_inverseComparison cal e p g, inv_inverseComparison, ← mul_assoc, inverseComparison, Units.mul_inv, one_mul, p.comparisonFamily_comparison]

public theorem isConnection (g : IsGaussManin X D) : IsConnection X e (X.connection e) := by
  have h : ∃ A, IsConnection X e A := ⟨_, isConnection_connectionMatrix cal e g⟩
  rw [CohomologyFamily.connection,dite_eq_left h]
  exact fun _ p => h.choose_spec p

public lemma connection_apply_of_gaussManin (g : IsGaussManin X D) (i : ι) (j k : n) :
    X.connection e i j k = e.repr (D i (e k)) j :=
  congrArg (fun A => A i j k)
    (eq_of_isConnection cal e (isConnection cal e g) (isConnection_connectionMatrix cal e g))

end OAI.NumberTheory.Transcendence.IteratedPeriods
