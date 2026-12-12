import OAI.RepresentationTheory.CurrentAlgebra.BracketRelations
import OAI.RepresentationTheory.JetSplitting

/-!
Adjoint power series coefficients identify the Lie bracket relations of the positive current modes.
-/

/-! Exponential into positive jets. -/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

open Graded.GL2Jet

private def series (v : TracelessMatrix) : MatrixSeries :=
  Matrix.of (fun i j => PowerSeries.mk (fun n => ((n.factorial : ℂ)⁻¹ • v.val ^ n) i j))

private theorem atN_series (v : TracelessMatrix) (n : ℕ) :
    coeff n (series v) = (n.factorial : ℂ)⁻¹ • v.val ^ n := by
  ext; rw [coeff_apply, series, Matrix.of_apply, PowerSeries.coeff_mk]

private theorem head_series (v : TracelessMatrix) : constantCoeff (series v) = 1 := by
  rw [← coeff_zero, atN_series]
  simp

private theorem unit_series (v : TracelessMatrix) : IsUnit (series v) := by
  rw [isUnit_iff_constantCoeff, head_series]
  exact isUnit_one

def matrixExp (v : TracelessMatrix) : BasedJet :=
  ⟨(unit_series v).unit, Units.ext (head_series v)⟩

theorem atN_matrixExp (v : TracelessMatrix) (n : ℕ) :
    coeff n (matrixExp v).val.val = (n.factorial : ℂ)⁻¹ • v.val ^ n :=
  atN_series v n

theorem reg_matrixExp : IsRegular linearCoordinates basedJets.O matrixExp :=
  reg_basedJets.mpr (reg_full
    (fun n => (((IsPolynomial.const ((n.factorial : ℂ)⁻¹)).smul
      ((poly_letter.map traceless.subtype).pow n))).congr
        (fun v => (atN_matrixExp v n).symm))
    (by simp only [base_n]; exact IsPolynomial.const _))

theorem matrixExp_smul (t : ℂ) (v : TracelessMatrix) :
    matrixExp (t • v) = basedJets.dilate t (matrixExp v) := by
  refine Subtype.ext (Units.ext (ext_atN fun n => ?_))
  rw [atN_matrixExp, Submodule.coe_smul_of_tower, smul_pow, smul_comm, ← atN_matrixExp,
      basedJets_dilate]
  ext
  rw [Matrix.smul_apply, coeff_apply, coeff_apply, dilate_val, PowerSeries.coeff_rescale]
  rfl

theorem matrixExp_zero : matrixExp 0 = 1 := by
  rw [← zero_smul ℂ (0 : TracelessMatrix), matrixExp_smul, split.positive]

theorem matrixExp_adj (g : G) (v : TracelessMatrix) :
    matrixExp (adj g v) = split.reductiveAction.ad g (matrixExp v) := by
  refine Subtype.ext (Units.ext (ext_atN fun n => ?_))
  rw [basedJets_ad]
  change _ = coeff n (Ad (constantUnit g) _)
  rw [coeff_Ad_constantUnit, atN_matrixExp, atN_matrixExp, adj_val, map_smul, map_pow]

theorem matrixExp_double (v : TracelessMatrix) :
    matrixExp ((2 : ℂ) • v) = matrixExp v * matrixExp v := by
  refine Subtype.ext (Units.ext (ext_atN fun n => ?_))
  have s : (2 : ℂ)^n = ∑ p ∈ Finset.antidiagonal n, (n.choose p.1 : ℂ) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => (n.choose i : ℂ))]
    exact_mod_cast (Nat.sum_range_choose n).symm
  change _ = coeff n ((matrixExp v).val.val * (matrixExp v).val.val)
  rw [atN_matrixExp, Submodule.coe_smul_of_tower, smul_pow, s, Finset.sum_smul,
    Finset.smul_sum, coeff_mul]
  refine Finset.sum_congr rfl fun p h => ?_
  rw [Finset.mem_antidiagonal] at h
  rw [atN_matrixExp, atN_matrixExp, smul_mul_smul_comm, ← pow_add, h, smul_smul]
  congr 1
  have nonzero (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [← h, Nat.choose_symm_add]
  have e := congrArg (Nat.cast (R := ℂ)) (Nat.add_choose_mul_factorial_mul_factorial p.1 p.2)
  push_cast at e
  field_simp [nonzero]
  linear_combination e

def jet : FreeGroupOnNonzeroMatrices →* BasedJet := γLift matrixExp

theorem jet_γ (v : TracelessMatrix) : jet (γ v) = matrixExp v :=
  γLift_apply matrixExp_zero v

theorem jet_dilation (t : ℂ) (x : FreeGroupOnNonzeroMatrices) :
    jet (dilation t x) = basedJets.dilate t (jet x) :=
  γ_ext (jet.comp _) ((basedJets.dilate t).comp jet) (by simp [dilation_γ, jet_γ, matrixExp_smul]) x

theorem jet_conjugation (g : G) (x : FreeGroupOnNonzeroMatrices) :
    jet (conjugation g x) = split.reductiveAction.ad g (jet x) :=
  γ_ext (jet.comp _) ((split.reductiveAction.ad g).comp jet)
    (by simp [conjugation_γ, jet_γ, matrixExp_adj]) x

def currentCoordinates := pullCoords basedJets.O jet

theorem admissibleCoordinates_currentCoordinates : AdmissibleCoordinates currentCoordinates :=
  admissibleCoordinates_pullCoords basedJets jet jet_dilation
    (reg_eq reg_matrixExp (fun _ => (jet_γ _).symm))
    (fun _ _ => by rw [jet_γ, map_mul, jet_γ, matrixExp_double])

theorem currentCoordinates_arrow :
    admissibleCoordinates_currentCoordinates.dilationGroup.DilationMap basedJets jet :=
  ⟨reg_pullCoords _ _, jet_dilation⟩

theorem currentCoordinates_surj : Function.Surjective currentCoordinates_arrow.reg.pull := by
  rintro ⟨_, f, h, rfl⟩
  exact ⟨⟨f, h⟩, rfl⟩

abbrev MatrixEnd := End ℂ M

/-- Adjoint generating series. -/
def adjointCoeff (m : ℕ) (q : BasedJet) : MatrixEnd where
  toFun x := coeff m (Ad q.val (constantMatrix x))
  map_add' _ _ := by rw [map_add, map_add, map_add]
  map_smul' c x := by
    have hl : constantMatrix (c • x) = c • constantMatrix x := by
      ext i j : 1
      change PowerSeries.C (c * x i j) = c • PowerSeries.C _
      rw [map_mul]
      ext
      rw [PowerSeries.coeff_C_mul, map_smul]
      rfl
    rw [hl, Ad_apply, mul_smul_comm, smul_mul_assoc, map_smul]; rfl

theorem adjointCoeff_apply (m : ℕ) (q : BasedJet) (x : M) :
    CurrentAlgebra.adjointCoeff m q x = coeff m (Ad q.val (constantMatrix x)) := rfl

theorem poly_adjointCoeff (m : ℕ) : IsPolynomial basedJets.O (CurrentAlgebra.adjointCoeff m) :=
  IsPolynomial.linear (fun x =>
    RegularMatrixSeries.ad (reg_basedJets.mp IsRegular.id) (RegularMatrixSeries.const (constantMatrix x)) m)

/-- Generation criterion. -/
theorem reg_adjointCoeff {X : Type} {Q : CoordinateRing X} {u : X → BasedJet} :
    IsRegular Q basedJets.O u ↔ ∀ m, IsPolynomial Q (fun x => CurrentAlgebra.adjointCoeff m
        (u x)) := by
  refine ⟨fun h m => (poly_adjointCoeff m).comp h, ?_⟩
  intro h
  exact reg_basedJets.mpr <| reg_proj.mpr fun i j n =>
    ((h n).map (LinearMap.applyₗ (matrixUnit i j))).congr (fun _ => by
      change CurrentAlgebra.adjointCoeff _ _ _ = _
      rw [adjointCoeff_apply, constantMatrix_e])

theorem adjointCoeff_dilation (m : ℕ) (t : ℂ) (q : BasedJet) :
    CurrentAlgebra.adjointCoeff m (basedJets.dilate t q) = t^m • CurrentAlgebra.adjointCoeff m
      q := by
  refine LinearMap.ext fun x => ?_
  rw [← sum_e x]
  simp only [map_sum, map_smul, LinearMap.smul_apply, adjointCoeff_apply, constantMatrix_e,
    basedJets_dilate, coeff_dilate_Ad]

def adjointCoeffCoord (m : ℕ) (l : Dual ℂ MatrixEnd) : basedJets.O :=
  ⟨fun q => l (CurrentAlgebra.adjointCoeff m q), ((poly_adjointCoeff m).map l).coord⟩

theorem adjointCoeff_weight (m : ℕ) (l : Dual ℂ MatrixEnd) :
    adjointCoeffCoord m l ∈ weightSpace basedJets m := by
  rw [mem_weight]
  intro t q
  change l (CurrentAlgebra.adjointCoeff _ _) = _
  rw [adjointCoeff_dilation, map_smul]
  rfl

theorem adjointCoeff_zero (q : BasedJet) : CurrentAlgebra.adjointCoeff 0 q = LinearMap.id :=
  LinearMap.ext fun x => by simp [adjointCoeff_apply, constantCoeff_Ad]

theorem adjointCoeff_unit (m : ℕ) :
    CurrentAlgebra.adjointCoeff m 1 = if m = 0 then LinearMap.id else 0 :=
  LinearMap.ext fun x => by
    rw [adjointCoeff_apply, show (1 : BasedJet).val = 1 from rfl, Ad_one, coeff_constantMatrix]
    split <;> rfl

theorem adjointCoeff_mul (m : ℕ) (q r : BasedJet) :
    CurrentAlgebra.adjointCoeff m (q*r) = ∑ p ∈ Finset.antidiagonal m,
      CurrentAlgebra.adjointCoeff p.2 q * CurrentAlgebra.adjointCoeff p.1 r := by
  refine LinearMap.ext fun x => ?_
  rw [adjointCoeff_apply, LinearMap.sum_apply,
    show (q*r).val = q.val*r.val from rfl, Ad_mul, ← Ad_sum]
  simp only [map_sum, coeff_smul]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.antidiagonal m)]
  refine Finset.sum_congr rfl fun p _ => ?_
  change _ = CurrentAlgebra.adjointCoeff p.2 q (CurrentAlgebra.adjointCoeff p.1 r x)
  conv_rhs => rw [← sum_e (CurrentAlgebra.adjointCoeff p.1 r x)]
  simp only [map_sum, map_smul, adjointCoeff_apply, constantMatrix_e, coeff_apply]

theorem adjointCoeff_apply_mul (m : ℕ) (q : BasedJet) (x y : M) :
    CurrentAlgebra.adjointCoeff m q (x*y) =
      ∑ p ∈ Finset.antidiagonal m, CurrentAlgebra.adjointCoeff p.1 q x *
        CurrentAlgebra.adjointCoeff p.2 q y := by
  simp only [adjointCoeff_apply, map_mul, coeff_mul]

private theorem diag : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by
  ext ⟨a, b⟩; simp; omega

theorem adjointCoeff_add (q r : BasedJet) :
    CurrentAlgebra.adjointCoeff 1 (q*r) = CurrentAlgebra.adjointCoeff 1 q +
      CurrentAlgebra.adjointCoeff 1 r := by
  rw [adjointCoeff_mul]
  simp [diag, adjointCoeff_zero]
  rfl

def adjointMap : TracelessMatrix →ₗ[ℂ] MatrixEnd :=
  (LinearMap.mul ℂ M - (LinearMap.mul ℂ M).flip) ∘ₗ traceless.subtype

theorem adjointMap_apply (v : TracelessMatrix) (x : M) : adjointMap v x = v.val*x-x*v.val := rfl

theorem adjointMap_inj : Function.Injective adjointMap :=
  (injective_iff_map_eq_zero adjointMap).mpr fun v hv =>
    bracket_center fun w => Subtype.ext (by rw [bracket_val, ← adjointMap_apply, hv]; rfl)

theorem adjointMap_bracket (v w : TracelessMatrix) :
    adjointMap (bracket v w) = adjointMap v * adjointMap w - adjointMap w * adjointMap v := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.sub_apply, End.mul_apply, adjointMap_apply, bracket_val, sub_mul,
    mul_sub, mul_assoc]
  abel

theorem adjointCoeff_matrixExp (v : TracelessMatrix) :
    CurrentAlgebra.adjointCoeff 1 (matrixExp v) = adjointMap v := by
  refine LinearMap.ext fun x => ?_
  have mul :
      Ad (matrixExp v).val (constantMatrix x) * (matrixExp v).val.val = (matrixExp v).val.val *
        constantMatrix x := by
    rw [Ad_apply, mul_assoc, Units.inv_val, mul_one]
  replace mul := congrArg (coeff 1) mul
  rw [coeff_mul, coeff_mul_constantMatrix] at mul
  simp [diag, atN_matrixExp, -coeff_zero] at mul
  rw [adjointCoeff_apply, adjointMap_apply, eq_sub_iff_add_eq, add_comm]
  simpa [constantCoeff_Ad] using mul

theorem adjointCoeff_jet (x : FreeGroupOnNonzeroMatrices) :
    CurrentAlgebra.adjointCoeff 1 (jet x) = adjointMap (sumGenerators x) := by
  induction x using letter_induction with
  | letter v => rw [jet_γ, sumGenerators_γ, adjointCoeff_matrixExp]
  | mul => simp [adjointCoeff_add, sumGenerators_mul, *]
  | inv x ih =>
    apply add_left_cancel (a := CurrentAlgebra.adjointCoeff 1 (jet x))
    rw [← adjointCoeff_add, ← map_mul, mul_inv_cancel, map_one, adjointCoeff_unit, ih,
        sumGenerators_inv]
    simp

theorem equivariantCoordinates_currentCoordinates : EquivariantCoordinates currentCoordinates where
  toGradedCoordinates := admissibleCoordinates_currentCoordinates.toGradedCoordinates
  le_free := admissibleCoordinates_currentCoordinates.le_free
  reg_conjugation := reg_into_pullCoords (reg_eq
    (split.reductiveAction.reg_ad.comp (IsRegular.fst.pair (currentCoordinates_arrow.reg.comp IsRegular.snd)))
    (fun _ => (jet_conjugation ..).symm))
  polynomial_sumGenerators := IsPolynomial.comap adjointMap adjointMap_inj
    (((poly_adjointCoeff 1).comp currentCoordinates_arrow.reg).congr adjointCoeff_jet)

end

end OAI.RepresentationTheory.CurrentAlgebra

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

section Vector

variable {N : Type} [Group N] {R : DilationGroup N}
  {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

private theorem exists_coordinate_retraction : ∃ p, p ∘ₗ R.O.val.toLinearMap = LinearMap.id :=
  LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr Subtype.val_injective)

/-- Speed evaluation on vector-valued regular functions. Extended linearly to all functions, but
no naturality is claimed there. -/
def directionalDeriv (X : Tangent R) : (N → U) →ₗ[ℂ] U :=
  integrate (X.val ∘ₗ exists_coordinate_retraction.choose)

theorem directionalDeriv_gen (X : Tangent R) (s : R.O) (v : U) :
    directionalDeriv X (fun x => ev x s • v) = X.val s • v := by
  have e : exists_coordinate_retraction.choose (fun x => ev x s) = s :=
    LinearMap.congr_fun exists_coordinate_retraction.choose_spec s
  rw [directionalDeriv, integrate_gen, LinearMap.comp_apply, e]

theorem directionalDeriv_map (X : Tangent R) {f : N → U} (hf : IsPolynomial R.O f) (l : U →ₗ[ℂ] W) :
    directionalDeriv X (fun x => l (f x)) = l (directionalDeriv X f) :=
  integrate_map _ hf l

theorem directionalDeriv_dual (X : Tangent R) {f : N → U} (hf : IsPolynomial R.O f) (l : Dual ℂ U) :
    l (directionalDeriv X f) = X.val ⟨_, (hf.map l).coord⟩ := by
  rw [directionalDeriv, integrate_dual _ hf, LinearMap.comp_apply]
  exact congrArg X.val (LinearMap.congr_fun exists_coordinate_retraction.choose_spec
      ⟨_, (hf.map l).coord⟩)

theorem directionalDeriv_mul (X : Tangent R) {A : Type} [Ring A] [_root_.Algebra ℂ A]
    {f g : N → A} (hf : IsPolynomial R.O f) (hg : IsPolynomial R.O g) :
    directionalDeriv X (fun x => f x * g x) = directionalDeriv X f * g 1 + f 1 *
      directionalDeriv X g := by
  induction hf with
  | add =>
    simp only [add_mul, map_add_fun, *]
    abel
  | @gen s hs a =>
    induction hg with
    | add =>
      simp only [mul_add, map_add_fun, *]
      abel
    | @gen t ht b =>
      let u : R.O := ⟨s, hs⟩
      let v : R.O := ⟨t, ht⟩
      have cs : s = (fun x => ev x u) := rfl
      have ct : t = (fun x => ev x v) := rfl
      rw [cs, ct, directionalDeriv_gen X u a, directionalDeriv_gen X v b]
      simp only [smul_mul_smul_comm, ← map_mul]
      rw [directionalDeriv_gen X (u*v) (a*b), tangent_mul, add_smul, mul_comm (X.val u), add_comm]

theorem directionalDeriv_tangentBracket (X Y : Tangent R) {f : N → U} (hf : IsPolynomial R.O f) :
    directionalDeriv (tangentBracket X Y) f =
      directionalDeriv Y (fun y => directionalDeriv X (fun x => f (x*y))) -
        directionalDeriv Y (fun y => directionalDeriv X (fun x => f (y*x))) := by
  induction hf with
  | add =>
    simp only [map_add_fun, *]
    abel
  | @gen s hs a =>
    let u : R.O := ⟨s, hs⟩
    have l (y) : directionalDeriv X (fun x => s (x*y) • a) = ev y (dL X u) • a :=
      by rw [ev_dL]; exact directionalDeriv_gen X (rightTrans R y u) a
    have r (y) : directionalDeriv X (fun x => s (y*x) • a) = ev y (dR X u) • a :=
      by rw [ev_dR]; exact directionalDeriv_gen X (leftTrans R y u) a
    simp only [l, r, directionalDeriv_gen]
    refine (directionalDeriv_gen (tangentBracket X Y) u a).trans ?_
    rw [tangentBracket_val, adjointDiff, LinearMap.sub_apply, map_sub, sub_smul]

theorem directionalDeriv_mul_right (X : Tangent R) {A : Type} [Ring A] [_root_.Algebra ℂ A]
    {f : N → A} (hf : IsPolynomial R.O f) (a : A) :
    directionalDeriv X (fun x => f x * a) = directionalDeriv X f * a :=
  directionalDeriv_map X hf ((LinearMap.mul ℂ A).flip a)

theorem directionalDeriv_mul_left (X : Tangent R) {A : Type} [Ring A] [_root_.Algebra ℂ A]
    {f : N → A} (hf : IsPolynomial R.O f) (a : A) :
    directionalDeriv X (fun x => a * f x) = a * directionalDeriv X f :=
  directionalDeriv_map X hf (LinearMap.mul ℂ A a)

end Vector

open Graded.GL2Jet

def adjointCoeffDeriv (m : ℕ) : Tangent basedJets →ₗ[ℂ] MatrixEnd where
  toFun X := directionalDeriv X (CurrentAlgebra.adjointCoeff m)
  map_add' _ _ := dual_ext fun l => by simp [directionalDeriv_dual _ (poly_adjointCoeff m)]
  map_smul' _ _ := dual_ext fun l => by simp [directionalDeriv_dual _ (poly_adjointCoeff m)]

variable {X Y : Tangent basedJets} {m n : ℕ}

theorem adjointCoeffDeriv_dual (l : Dual ℂ MatrixEnd) :
    l (adjointCoeffDeriv m X) = X.val (adjointCoeffCoord m l) :=
  directionalDeriv_dual X (poly_adjointCoeff m) l

theorem HasWeight.adjointCoeffDeriv_ne (hx : HasWeight X n) (ne : m ≠ n) :
    adjointCoeffDeriv m X = 0 :=
  dual_ext fun l => by rw [map_zero, adjointCoeffDeriv_dual, hx.weight (adjointCoeff_weight ..) ne]

theorem adjointCoeffDeriv_zero (hx : ∀ m, adjointCoeffDeriv m X = 0) : X = 0 := by
  refine tangentKernel_zero X ?_
  change IsRegular (kernelCoordinates X) basedJets.O (fun q => q)
  refine reg_adjointCoeff.mpr fun m => IsPolynomial.of_dual ((poly_adjointCoeff m).mono le_top)
    (fun l => ?_)
  exact ⟨adjointCoeffCoord m l, show X.val _ =
      0 by rw [← adjointCoeffDeriv_dual, hx, map_zero], rfl⟩

theorem HasWeight.adjointCoeffDeriv_ext (hx : HasWeight X m) (hy : HasWeight Y m)
    (eq : adjointCoeffDeriv m X = adjointCoeffDeriv m Y) :
    X = Y := by
  refine sub_eq_zero.mp (adjointCoeffDeriv_zero (fun n => ?_))
  rw [map_sub, sub_eq_zero]
  by_cases e : n = m
  · rwa [e]
  · rw [hx.adjointCoeffDeriv_ne e, hy.adjointCoeffDeriv_ne e]

theorem HasWeight.adjointCoeffDeriv_tangentBracket (hx : HasWeight X m) (hy : HasWeight Y n) :
    adjointCoeffDeriv (m+n) (CurrentAlgebra.tangentBracket X Y) =
      adjointCoeffDeriv m X * adjointCoeffDeriv n Y - adjointCoeffDeriv n Y *
        adjointCoeffDeriv m X := by
  refine (directionalDeriv_tangentBracket X Y (poly_adjointCoeff _)).trans ?_
  simp only [adjointCoeff_mul, map_sum_fun, directionalDeriv_mul_right _ (poly_adjointCoeff _),
      directionalDeriv_mul_left _ (poly_adjointCoeff _)]
  have single {U V : Tangent basedJets} {i j : ℕ} (hu : HasWeight U i) (_hv : HasWeight V j)
      (h : j+i = m+n) :
      (∑ p ∈ Finset.antidiagonal (m+n), adjointCoeffDeriv p.2 U * adjointCoeffDeriv p.1 V) =
        adjointCoeffDeriv i U * adjointCoeffDeriv j V := by
    refine Finset.sum_eq_single_of_mem (j, i) (Finset.mem_antidiagonal.mpr h) ?_
    rintro ⟨k, l⟩ hp hne
    simp at hp hne
    rw [hu.adjointCoeffDeriv_ne (show l ≠ i by omega), zero_mul]
  exact congrArg₂ (· - ·) (single hx hy (add_comm _ _)) (single hy hx rfl)

theorem adjointCoeffDeriv_eval (m : ℕ) (X : Tangent basedJets) (x : M) :
    directionalDeriv X (fun q => CurrentAlgebra.adjointCoeff m q x) = adjointCoeffDeriv m X x :=
  directionalDeriv_map X (poly_adjointCoeff m) (LinearMap.applyₗ x)

theorem adjointCoeffDeriv_mul (m : ℕ) (X : Tangent basedJets) (x y : M) :
    adjointCoeffDeriv m X (x*y) = adjointCoeffDeriv m X x * y + x * adjointCoeffDeriv m X y := by
  have p (i : ℕ) (a : M) : IsPolynomial basedJets.O (fun q => CurrentAlgebra.adjointCoeff i q a) :=
    (poly_adjointCoeff i).map (LinearMap.applyₗ a)
  rw [← adjointCoeffDeriv_eval]
  simp only [adjointCoeff_apply_mul, map_sum_fun, directionalDeriv_mul X (p _ x) (p _ y),
      adjointCoeffDeriv_eval,
    adjointCoeff_unit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single_of_mem (m, 0) (by simp)]
    · simp
    · rintro ⟨k, l⟩ hp hne; simp at hp hne; simp [show l ≠ 0 by omega]
  · rw [Finset.sum_eq_single_of_mem (0, m) (by simp)]
    · simp
    · rintro ⟨k, l⟩ hp hne; simp at hp hne; simp [show k ≠ 0 by omega]

theorem adjointMap_part (x y : M) :
    adjointMap (tracelessPart x) y = x*y-y*x := by
  rw [adjointMap_apply]
  change (x - (1/2 : ℂ) • x.trace • 1) * _ - _ * (x - (1/2 : ℂ) • x.trace • 1) = _
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  abel

theorem adjointMap_deriv (D : MatrixEnd) (h : ∀ x y, D (x*y) = D x * y + x * D y) :
    ∃ v, D = adjointMap v := by
  let a : M := Matrix.of fun i j => D (matrixUnit j 0) i 0
  refine ⟨tracelessPart a, LinearMap.ext fun x => ?_⟩
  rw [adjointMap_part, eq_sub_iff_add_eq]
  ext i j
  have s : x * matrixUnit j 0 = ∑ k, x k j • matrixUnit k 0 := by
    ext b c
    by_cases hc : 0 = c <;>
      simp [Matrix.mul_apply, Matrix.sum_apply, matrixUnit, Matrix.single_apply, hc]
  have z := congrArg (fun b : M => b i 0) (h x (matrixUnit j 0)).symm
  rw [Matrix.add_apply, show (D x * (matrixUnit j 0 : M)) i 0 = D x i j by
    rw [matrixUnit, Matrix.mul_single_apply_same, mul_one], s] at z
  simpa only [map_sum, map_smul, Matrix.sum_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, a, Matrix.of_apply, mul_comm] using z

theorem adjointCoeffDeriv_adjointMap (m : ℕ) (X : Tangent basedJets) :
    ∃ v, adjointCoeffDeriv m X = adjointMap v :=
  adjointMap_deriv _ (adjointCoeffDeriv_mul m X)

end

end OAI.RepresentationTheory.CurrentAlgebra

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

section

variable {N K : Type} [Group N] [Group K] {R : DilationGroup N} {S : DilationGroup K}
  {m : ℕ} {X Y : Tangent R}

theorem HasWeight.zero : HasWeight (0 : Tangent R) m := fun _ _ _ _ => rfl

theorem HasWeight.add (h : HasWeight X m) (k : HasWeight Y m) : HasWeight (X+Y) m :=
  fun _ _ hf ne => by simp [h hf ne, k hf ne]

theorem HasWeight.smul (h : HasWeight X m) (c : ℂ) : HasWeight (c • X) m :=
  fun _ _ hf ne => by simp [h hf ne]

theorem pushforward_inj {p : N →* K} (h : R.DilationMap S p)
    (sur : Function.Surjective h.reg.pull) : Function.Injective (pushforward h) :=
  fun _ _ e => tangent_ext (fun f => by
    obtain ⟨g, rfl⟩ := sur f
    rw [← pushforward_val h, ← pushforward_val h, e])

theorem Primitive.detect {f : R.O} (hp : Primitive f) (hm : 0 < m) (hf : f ∈ weightSpace R m)
    (h : ∀ X : Tangent R, HasWeight X m → X.val f = 0) : f = 0 := by
  refine ev_ext fun x => ?_
  rw [map_zero]
  let X : Tangent R := ⟨_, (mem_tangentSpace _).mpr (tangentCondition_logDerivR.post
    ((ev x).toLinearMap ∘ₗ R.levels.proj (loopDegree m)))⟩
  have hx : HasWeight X m := fun _ _ hg ne => by
    change ev x (R.levels.proj _ (logarithmicDerivative R _)) = _
    rw [R.levels.proj_eq_zero_of_ne ne.symm (graded_logDerivR hg), map_zero]
  have e : rightTrans R x⁻¹ f = f + ev x⁻¹ f • 1 :=
    ev_ext fun y => by simpa [ev_rightTrans] using hp y x⁻¹
  have z : ev x (R.levels.proj (loopDegree m) (logarithmicDerivative R f)) = 0 := h X hx
  rw [R.levels.mem_component.mp (graded_logDerivR hf), ev_logDerivR, e,
    map_add, map_smul, euler_one R.gra, smul_zero, add_zero, euler_weight hf, map_smul] at z
  exact (smul_eq_zero.mp z).resolve_left (by exact_mod_cast hm.ne')

theorem Generators.SeparatesPrimitives.push {s : Generators R} (hs : s.SeparatesPrimitives)
    {p : N →* K} (h : R.DilationMap S p) (pos : S.Positive)
    (onto : ∀ {m : ℕ}, 0 < m → ∀ Y : Tangent S, HasWeight Y m → ∃ X, pushforward h X = Y) :
    (s.push h).SeparatesPrimitives where
  positive := pos
  test {m} hm {f} hf hp e := by
    have z : h.reg.pull f = 0 := hs.test hm (h.pull hf)
      (fun x y => by simp only [ev_pull, map_mul, hp _ _]) e
    refine hp.detect hm hf (fun Y hy => ?_)
    obtain ⟨X, rfl⟩ := onto hm Y hy
    rw [pushforward_val, z, map_zero]

end

open Graded.GL2Jet

abbrev currentGroup := equivariantCoordinates_currentCoordinates.dilationGroup

private def currentCoeff (m : ℕ) : Tangent currentGroup →ₗ[ℂ] MatrixEnd :=
  adjointCoeffDeriv m ∘ₗ pushforward currentCoordinates_arrow

variable {m n : ℕ} {X Y : Tangent currentGroup}

private theorem currentCoeff_ext (h : HasWeight X m) (k : HasWeight Y m)
    (e : currentCoeff m X = currentCoeff m Y) :
    X = Y :=
  pushforward_inj currentCoordinates_arrow currentCoordinates_surj
    ((h.pushforward currentCoordinates_arrow).adjointCoeffDeriv_ext
      (k.pushforward currentCoordinates_arrow) e)

private theorem currentCoeff_tangentBracket (h : HasWeight X m) (k : HasWeight Y n) :
    currentCoeff (m+n) (tangentBracket X Y) = currentCoeff m X * currentCoeff n Y -
      currentCoeff n Y * currentCoeff m X := by
  rw [currentCoeff, LinearMap.comp_apply, pushforward_tangentBracket]
  exact (h.pushforward currentCoordinates_arrow).adjointCoeffDeriv_tangentBracket
    (k.pushforward currentCoordinates_arrow)

private theorem currentCoeff_run (v : TracelessMatrix) :
    currentCoeff 1 (equivariantCoordinates_currentCoordinates.generators.tangentMap v) =
      adjointMap v := by
  refine dual_ext fun l => ?_
  rw [currentCoeff, LinearMap.comp_apply, adjointCoeffDeriv_dual, pushforward_val]
  refine (firstTangent_weight equivariantCoordinates_currentCoordinates.positive _
      (currentCoordinates_arrow.pull (adjointCoeff_weight ..))).trans ?_
  change l (CurrentAlgebra.adjointCoeff 1 (jet (γ v))) = _
  rw [jet_γ, adjointCoeff_matrixExp]

private theorem exists_mode (m : ℕ) (hm : 0 < m) (v : TracelessMatrix) :
    ∃ X : Tangent currentGroup, HasWeight X m ∧ currentCoeff m X = adjointMap v := by
  cases m with
  | zero => omega
  | succ m =>
    induction m generalizing v with
    | zero => exact ⟨_,equivariantCoordinates_currentCoordinates.generators.hasWeight v,currentCoeff_run v⟩
    | succ m ih =>
      induction v using on_bracket with
      | base x y =>
        obtain ⟨X, hX, e⟩ := ih x (by omega)
        exact ⟨_, hX.tangentBracket (equivariantCoordinates_currentCoordinates.generators.hasWeight
              y), by
          rw [currentCoeff_tangentBracket hX (equivariantCoordinates_currentCoordinates.generators.hasWeight y), e, currentCoeff_run, adjointMap_bracket]⟩
      | add x y hx hy =>
        obtain ⟨X, hX, e⟩ := hx
        obtain ⟨Y, hY, d⟩ := hy
        exact ⟨_, hX.add hY, by rw [map_add, map_add, e, d]⟩

private def positiveMode (m : ℕ) (hm : 0 < m) : TracelessMatrix →ₗ[ℂ] Tangent currentGroup where
  toFun v := (exists_mode m hm v).choose
  map_add' v w := currentCoeff_ext (exists_mode m hm _).choose_spec.1
    ((exists_mode m hm v).choose_spec.1.add (exists_mode m hm w).choose_spec.1) (by
      rw [(exists_mode m hm (v+w)).choose_spec.2, map_add, map_add,
        (exists_mode m hm v).choose_spec.2, (exists_mode m hm w).choose_spec.2])
  map_smul' c v := currentCoeff_ext (exists_mode m hm _).choose_spec.1
    ((exists_mode m hm v).choose_spec.1.smul c) (by
      change _ = currentCoeff m (c • _)
      rw [(exists_mode m hm (c • v)).choose_spec.2, map_smul, map_smul, (exists_mode m hm v).choose_spec.2])

def mode (m : ℕ) : TracelessMatrix →ₗ[ℂ] Tangent currentGroup :=
  if h : 0 < m then positiveMode m h else 0

theorem hasWeight_mode (m : ℕ) (v : TracelessMatrix) : HasWeight (mode m v) m := by
  unfold mode
  split
  next h => exact (exists_mode m h v).choose_spec.1
  exact HasWeight.zero

private theorem currentCoeff_mode (hm : 0 < m) (v : TracelessMatrix) :
    currentCoeff m (mode m v) = adjointMap v := by
  rw [mode, dite_eq_left hm]
  exact (exists_mode m hm v).choose_spec.2

theorem mode_one (v : TracelessMatrix) :
    mode 1 v = equivariantCoordinates_currentCoordinates.generators.tangentMap v :=
  currentCoeff_ext (hasWeight_mode _ _)
    (equivariantCoordinates_currentCoordinates.generators.hasWeight v)
    (by rw [currentCoeff_mode (by decide), currentCoeff_run])

theorem mode_inj (hm : 0 < m) : Function.Injective (mode m) :=
  fun _ _ h => adjointMap_inj (by rw [← currentCoeff_mode hm, ← currentCoeff_mode hm, h])

theorem tangentBracket_mode (hm : 0 < m) (hn : 0 < n) (v w : TracelessMatrix) :
    tangentBracket (mode m v) (mode n w) = mode (m+n) (bracket v w) :=
  currentCoeff_ext ((hasWeight_mode m v).tangentBracket (hasWeight_mode n w)) (hasWeight_mode _ _)
    (by
    rw [currentCoeff_tangentBracket (hasWeight_mode _ _) (hasWeight_mode _ _), currentCoeff_mode hm,
        currentCoeff_mode hn,
      currentCoeff_mode (Nat.add_pos_left hm n), adjointMap_bracket])

theorem separatesPrimitives_jet :
    (equivariantCoordinates_currentCoordinates.generators.push
        currentCoordinates_arrow).SeparatesPrimitives := by
  refine equivariantCoordinates_currentCoordinates.separatesPrimitives.push currentCoordinates_arrow
    split.positive ?_
  intro m hm Z hz
  obtain ⟨v, h⟩ := adjointCoeffDeriv_adjointMap m Z
  exact ⟨_, ((hasWeight_mode m v).pushforward currentCoordinates_arrow).adjointCoeffDeriv_ext hz
    ((currentCoeff_mode hm v).trans h.symm)⟩

theorem currentCoordinates_bij : Function.Bijective currentCoordinates_arrow.reg.pull :=
  ⟨separatesPrimitives_jet.dense currentCoordinates_arrow
      (fun v => ⟨equivariantCoordinates_currentCoordinates.generators.tangentMap v, rfl⟩),
      currentCoordinates_surj⟩

def iteratedBracket : (n : ℕ) → (Fin (n+1) → TracelessMatrix) → TracelessMatrix
  | 0, t => t 0
  | n+1, t => bracket (t 0) (iteratedBracket n (Fin.tail t))

def currentRelations : BracketRelations := fun n =>
  {p | Finsupp.linearCombination ℂ (iteratedBracket (n+1)) p = 0}

theorem iteratedTangentBracket_mode (n : ℕ) (t : Fin (n+1) → TracelessMatrix) :
    equivariantCoordinates_currentCoordinates.generators.iteratedTangentBracket n t =
      mode (n+1) (iteratedBracket n t) := by
  induction n with
  | zero => exact (mode_one _).symm
  | succ n ih =>
    rw [Generators.iteratedTangentBracket, ih, ← mode_one,
      tangentBracket_mode (by decide) (by omega), add_comm 1, iteratedBracket]

theorem bracketSum_mode (n : ℕ) (z : (Fin (n+1) → TracelessMatrix) →₀ ℂ) :
    equivariantCoordinates_currentCoordinates.generators.bracketSum n z =
      mode (n+1) (Finsupp.linearCombination ℂ (iteratedBracket n) z) := by
  simp [Generators.bracketSum, Finsupp.linearCombination_apply, Finsupp.sum,
      iteratedTangentBracket_mode]

theorem relations_currentCoordinates :
    equivariantCoordinates_currentCoordinates.relations = currentRelations := by
  funext n
  refine Set.ext fun z => ?_
  change equivariantCoordinates_currentCoordinates.generators.bracketSum (n+1) z = 0 ↔
    Finsupp.linearCombination ℂ (iteratedBracket _) z = 0
  rw [bracketSum_mode, map_eq_zero_iff _ (mode_inj (by omega))]

theorem model_loop : model currentRelations = currentCoordinates :=
  relations_currentCoordinates ▸ equivariantCoordinates_currentCoordinates.model_relations

theorem saturatedRelations_loop : SaturatedRelations currentRelations :=
  relations_currentCoordinates ▸ equivariantCoordinates_currentCoordinates.saturatedRelations

end

end OAI.RepresentationTheory.CurrentAlgebra
