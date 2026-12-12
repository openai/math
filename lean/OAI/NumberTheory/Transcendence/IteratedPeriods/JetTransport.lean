module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.JetSectionData
import OAI.NumberTheory.Transcendence.Schanuel.Osculation.Connection
import OAI.Analysis.Nash.MatrixConnection
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-!
# Covariant derivatives of comparison series

For an algebraically independent parameter tuple, derivations of its algebraic
closure lift to derivations of the complex numbers. The covariant derivative on
a row of power series then commutes with comparison against the differentiated
Betti section.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix PowerSeries OAI.Analysis.Nash OAI.Analysis.MatrixConnection
open OAI.Algebra.PowerSeries OAI.NumberTheory.Transcendence.Schanuel.Osculation
open scoped Matrix.Norms.Elementwise

variable {ι e : Type} {x : ι → ℂ}

local notation "k" => aclQ x
local notation "A" => PowerSeries (aclQ x)

open IntermediateField

private def transcendenceParameters (x : ι → ℂ) (i : ι) : aclQ x :=
  ⟨x i, le_acl _ (subset_adjoin _ _ (Set.mem_range_self i))⟩

private lemma isTranscendenceBasis_transcendenceParameters (ai : AlgebraicIndependent ℚ x) :
    IsTranscendenceBasis ℚ (transcendenceParameters x) := by
  refine tb_iff.mpr ⟨.of_comp (aclQ x).val ai, top_unique ?_⟩
  intro z _
  erw [← map_mem_acl (aclQ x).val, adjoin_map, ← Set.range_comp]
  exact z.property

/-- Coefficient of a row, lifted to ℂ. -/
private def rowCoeff (n : ℕ) (W : e → A) := (aclQ x).val ∘ coeff n ∘ W

private lemma rowCoeff_ext {W W' : e → A} (h : ∀ n, rowCoeff n W = rowCoeff n W') : W = W' := by
  funext j
  exact PowerSeries.ext (fun n => Subtype.ext (congrFun (h n) j))

variable [Fintype ι] [DecidableEq ι] [Fintype e] [DecidableEq e]
variable {U : Set (Option ι → ℂ)} {E : ComparisonFamily U e}
  {f : (Option ι → ℂ) → e → ℂ}

local notation "c" => withLineCoordinate x 0
local notation "compare" => comparisonSeriesRow (E.comparison (withLineCoordinate x 0))
local notation "vec " i:max => Pi.single (some i) (1 : ℂ)

private lemma comparisonSeriesRow_eq_iff (an : AnalyticAt ℂ f c) (b) (W : e → A) :
    compare W = axisTaylorSeries x b f ↔
      ∀ n, rowCoeff n W = ((b : ℚ) ^ n / n.factorial) •
        deRhamRow E (iteratedCoordinateDerivative (List.replicate n none) f) c := by
  have row n : coeff n ∘ compare W = rowCoeff n W ᵥ* E.comparisonMatrix c := by
    rw [coeff_comparisonSeriesRow, comparisonRow_apply]
    rfl
  simp only [← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
  constructor
  · intro h n
    rw [deRhamRow, ← smul_vecMul, ← coeff_axisTaylorSeries an, ← h, row, vecMul_vecMul,
      mul_nonsing_inv (E.comparisonMatrix c)
      ((isUnit_iff_isUnit_det _).mp (E.comparison c).isUnit), vecMul_one]
  · intro h
    funext j
    apply PowerSeries.ext
    intro n
    apply congrFun (f := coeff n ∘ compare W) (g := coeff n ∘ axisTaylorSeries x b f) _ j
    rw [row, coeff_axisTaylorSeries an, h, smul_vecMul, deRhamRow_mul_comparisonMatrix]

private lemma covDeriv_axis_eq {b : ℕ} (an : AnalyticAt ℂ f c) (W W' : e → A)
    (hw : compare W = axisTaylorSeries x b f) (hw' : compare W' = axisTaylorSeries x b (coordinateDerivative none f)) :
    DetectsScalars.covDeriv (derivative.restrictScalars ℚ) 0 W = b • W' := by
  refine rowCoeff_ext fun n => ?_
  have r : rowCoeff n (b • W') = (b : ℚ) • rowCoeff n W' := by
    rw [Nat.cast_smul_eq_nsmul]
    funext j
    simp only [rowCoeff, Function.comp_apply, Pi.smul_apply, map_nsmul]
  have l : rowCoeff n (DetectsScalars.covDeriv (derivative.restrictScalars ℚ) 0 W) =
      ((n : ℚ) + 1) • rowCoeff (n + 1) W := by
    funext j
    simp [rowCoeff, DetectsScalars.covDeriv, coeff_derivative, mul_comm, Rat.smul_def]
  rw [l, r, (comparisonSeriesRow_eq_iff an ..).mp hw,
    (comparisonSeriesRow_eq_iff (analyticAt_coordinateDerivative an none) ..).mp hw']
  unfold deRhamRow
  rw [smul_smul, smul_smul, List.replicate_succ, iteratedCoordinateDerivative_cons,
    (iteratedCoordinateDerivative_coordinateDerivative an _ none).eq_of_nhds]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

variable (good : E.IsAnalytic) (hx : withLineCoordinate x 0 ∈ U) [NashTheory]
include good hx

omit [DecidableEq ι] good hx in
private lemma deRhamRow_mem_aclQ (s : HasNashDeRhamRow E c f) (j) :
    deRhamRow E f c j ∈ k :=
  ((NashAt.apply s j).comp_of_eq (nashAt_withLineCoordinate_zero x) rfl).mem_aclQ

/-- A section Nash in de Rham coordinates has a formal row over `aclQ x`. -/
lemma exists_comparisonSeriesRow (s : HasNashDeRhamRow E c f) (b) :
    ∃ W : e → A, compare W = axisTaylorSeries x b f := by
  let v n := ((b : ℚ) ^ n / n.factorial) •
    deRhamRow E (iteratedCoordinateDerivative (List.replicate n none) f) c
  have mem n j : v n j ∈ k := SMulMemClass.smul_mem _
    (deRhamRow_mem_aclQ (s.of_iteratedCoordinateDerivative good hx _) j)
  refine ⟨fun j => PowerSeries.mk fun n => ⟨v n j, mem n j⟩, ?_⟩
  rw [comparisonSeriesRow_eq_iff (s.analyticAt (good.analytic hx))]
  intro n
  funext j
  simp [rowCoeff, v]

private lemma deRhamRow_parameterDerivative (s : HasNashDeRhamRow E c f) (i : ι) {D : Derivation ℚ ℂ ℂ}
    (delta : ∀ j, D (x j) = if i = j then 1 else 0) :
    deRhamRow E (coordinateDerivative (some i) f) c =
      DetectsScalars.covDeriv D (connection E.comparisonMatrix c (vec i))ᵀ (deRhamRow E f c) := by
  change _ = D ∘ deRhamRow E f c - _ *ᵥ _
  rw [s.deRhamRow_coordinateDerivative (good.analytic hx), mulVec_transpose, NashAt.derivation_pi s D]
  have : D ∘ c = vec i := by
    funext j
    cases j <;> simp [withLineCoordinate, Pi.single_apply, delta, eq_comm]
  rw [this]
  rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq e] [NashTheory] good hx in
private lemma rowCoeff_covDeriv {d : Derivation ℚ k k} {D : Derivation ℚ ℂ ℂ}
    (ext : ∀ z : k, (d z : ℂ) = D z) (M : Matrix e e k) (n) (W : e → A) :
    rowCoeff n (DetectsScalars.covDeriv (coeffDeriv d) (M.map C) W) =
      DetectsScalars.covDeriv D (M.map (aclQ x).val) (rowCoeff n W) := by
  funext j
  simp [rowCoeff, DetectsScalars.covDeriv, coeff_coeffDeriv, ext, mulVec, dotProduct]

private lemma covDeriv_parameter_eq {b : ℕ} (s : HasNashDeRhamRow E c f) (i : ι) {d : Derivation ℚ k k}
    (delta : ∀ j, d (transcendenceParameters x j) = if i = j then 1 else 0)
    {M : Matrix e e k} (mat : M.map (aclQ x).val = (connection E.comparisonMatrix c (vec i))ᵀ)
    (W W' : e → A) (hw : compare W = axisTaylorSeries x b f)
    (hw' : compare W' = axisTaylorSeries x b (coordinateDerivative (some i) f)) :
    DetectsScalars.covDeriv (coeffDeriv d) (M.map C) W = W' := by
  obtain ⟨D, ext⟩ := Fields.extend_derivation (E := ℂ) ((Algebra.linearMap k ℂ).compDer d)
  have extz (z : k) : (d z : ℂ) = D z := DFunLike.congr_fun ext.symm z
  have delta' j : D (x j) = if i = j then 1 else 0 := by
    change D (transcendenceParameters x j) = _
    rw [← extz, delta]
    split <;> rfl
  have an := s.analyticAt (good.analytic hx)
  refine rowCoeff_ext fun n => ?_
  rw [rowCoeff_covDeriv extz, mat, (comparisonSeriesRow_eq_iff an ..).mp hw, map_smul,
    ← deRhamRow_parameterDerivative good hx (s.of_iteratedCoordinateDerivative good hx _) i delta',
    (comparisonSeriesRow_eq_iff (analyticAt_coordinateDerivative an (some i)) ..).mp hw']
  unfold deRhamRow
  rw [(iteratedCoordinateDerivative_coordinateDerivative an _ _).eq_of_nhds]

/-- Construct comparison-compatible covariant derivatives over the algebraic closure
of the parameter field. -/
theorem exists_jetTransport (ai : AlgebraicIndependent ℚ x) :
    ∃ d : Coords k e ι, JetSectionData E x d := by
  let N i : Matrix e e k := Matrix.of fun p q => ⟨connection E.comparisonMatrix c (vec i) q p,
    ((good.conn hx (some i)).entries q p |>.comp_of_eq (nashAt_withLineCoordinate_zero x) rfl).mem_aclQ⟩
  have basis := isTranscendenceBasis_transcendenceParameters ai
  choose Ds hD using fun i : ι =>
    Fields.exists_derivation basis.1 (fun j => if i = j then (1 : k) else 0)
  let D : Option ι → Derivation ℚ A A
    | none => derivative.restrictScalars ℚ
    | some i => coeffDeriv (Ds i)
  let M : Option ι → Matrix e e A
    | none => 0
    | some i => (N i).map C
  have delta (i j) : D i (coord (transcendenceParameters x) j) = if i = j then 1 else 0 := by
    cases i <;> cases j <;>
      simp [D, coord, coeffDeriv_C, coeffDeriv_X, hD, apply_ite C]
  let ops : Coords k e ι := {
    z := transcendenceParameters x
    basis := basis
    op i := DetectsScalars.covDeriv (D i) (M i)
    deriv i b := ⟨_, DetectsScalars.covDeriv_smul _ _ b⟩
    self := by
      intro i v
      rw [DetectsScalars.covDeriv_smul, delta, ite_eq_left rfl, one_smul]
    apart := by
      intro i j h v
      rw [DetectsScalars.covDeriv_smul, delta, ite_eq_right h, zero_smul, add_zero]
  }
  refine ⟨ops, fun _ => exists_comparisonSeriesRow good hx, ?_⟩
  intro f s b i W W' hw hw'
  cases i with
  | none => exact covDeriv_axis_eq (s.analyticAt (good.analytic hx)) _ _ hw hw'
  | some i =>
    rw [Option.elim_some, one_smul]
    exact covDeriv_parameter_eq good hx s i (hD i) (M := N i) rfl _ _ hw hw'

end OAI.NumberTheory.Transcendence.IteratedPeriods
