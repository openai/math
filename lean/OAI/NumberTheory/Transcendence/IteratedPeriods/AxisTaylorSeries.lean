module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonSectionDerivatives
public import OAI.NumberTheory.Transcendence.IteratedPeriods.DetectorSeeds
public import OAI.NumberTheory.Transcendence.Schanuel.Osculation.Operators
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Taylor series on a comparison axis

Restrict a holomorphic row to the extra coordinate of an affine parameter family.
The coefficient of order `n` is its iterated coordinate derivative divided by
`n!`, with the corresponding power of the axis dilation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix PowerSeries Filter OAI.Analysis.Nash
open OAI.NumberTheory.Transcendence.Schanuel
open scoped Topology

section ComparisonSeries

variable {e f : Type*} {k : IntermediateField ℚ ℂ}

/-- Expand each component of a holomorphic row at zero. -/
def taylorSeriesRow (v : ℂ → e → ℂ) : e → PowerSeries ℂ :=
  fun i => taylorSeries 0 (fun z => v z i)

lemma constant_taylorSeriesRow (v : ℂ → e → ℂ) : Osculation.constant (taylorSeriesRow v) = v 0 :=
  funext fun _ => constantCoeff_taylorSeries ..

variable [Fintype e]

lemma coeff_vecMul_map_C {R : Type*} [CommRing R] (M : Matrix e f R)
    (v : e → PowerSeries R) (n : ℕ) :
    coeff n ∘ (v ᵥ* M.map C) = (coeff n ∘ v) ᵥ* M := by
  funext i
  simp [vecMul, dotProduct]

variable [DecidableEq e]

/-- Compare a de Rham row with complex Betti coordinates at the chosen point. -/
def comparisonRow (c : GL e ℂ) : (e → k) →ₗ[k] (e → ℂ) :=
  (vecMulLinear c.val).restrictScalars k ∘ₗ LinearMap.pi (fun i =>
    Algebra.linearMap k ℂ ∘ₗ LinearMap.proj i)

lemma comparisonRow_apply (c : GL e ℂ) (v : e → k) :
    comparisonRow c v = (fun i => (v i : ℂ)) ᵥ* c.val := rfl

/-- Apply the fixed comparison matrix to a row of formal series. -/
def comparisonSeriesRow (c : GL e ℂ) (v : e → PowerSeries k) : e → PowerSeries ℂ :=
  (Osculation.lift ∘ v) ᵥ* c.val.map C

lemma coeff_comparisonSeriesRow (c : GL e ℂ) (v : e → PowerSeries k) (n : ℕ) :
    coeff n ∘ comparisonSeriesRow c v = comparisonRow c (coeff n ∘ v) := by
  rw [comparisonSeriesRow, coeff_vecMul_map_C, comparisonRow_apply]
  rfl

lemma comparisonSeriesRow_zero (c : GL e ℂ) :
    comparisonSeriesRow c (0 : e → PowerSeries k) = 0 := by
  rw [comparisonSeriesRow, show Osculation.lift ∘ (0 : e → PowerSeries k) = 0 from
    funext (fun _ => map_zero _), zero_vecMul]

lemma comparisonSeriesRow_add (c : GL e ℂ) (v w : e → PowerSeries k) :
    comparisonSeriesRow c (v + w) = comparisonSeriesRow c v + comparisonSeriesRow c w := by
  unfold comparisonSeriesRow
  rw [← add_vecMul]
  congr 1

lemma comparisonSeriesRow_smul (c : GL e ℂ) (a : PowerSeries k) (v : e → PowerSeries k) :
    comparisonSeriesRow c (a • v) = Osculation.lift a • comparisonSeriesRow c v := by
  unfold comparisonSeriesRow
  rw [← smul_vecMul]
  congr 1
  funext i
  simp

end ComparisonSeries

variable {ι e : Type}

variable [Fintype ι]

lemma nashAt_withLineCoordinate_zero (x : ι → ℂ) : NashAt x (fun y => withLineCoordinate y 0) :=
  .pi (by rintro (_|i); exact .zero; exact .eval i)

lemma analyticAt_withLineCoordinate (x : ι → ℂ) (z : ℂ) : AnalyticAt ℂ (withLineCoordinate x) z :=
  .pi (by rintro (_|i); exact analyticAt_id; exact analyticAt_const)

variable [DecidableEq ι] {x : ι → ℂ}

section
variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]

variable {f g : (ι → ℂ) → R}

omit [Fintype ι] in
lemma coordinateDerivative_congr (e : f =ᶠ[𝓝 x] g) (i) :
    coordinateDerivative i f =ᶠ[𝓝 x] coordinateDerivative i g :=
  e.fderiv (𝕜 := ℂ) |>.mono fun _ h => DFunLike.congr_fun h _

variable [CompleteSpace R]

lemma coordinateDerivative_comm (h : AnalyticAt ℂ f x) (i j) :
    coordinateDerivative i (coordinateDerivative j f) =ᶠ[𝓝 x] coordinateDerivative j (coordinateDerivative i f) := by
  filter_upwards [h.eventually_analyticAt] with y hy
  unfold coordinateDerivative
  rw [fderiv_clm_apply hy.fderiv.differentiableAt (u := fun _ => Pi.single j 1) (by fun_prop),
      fderiv_clm_apply hy.fderiv.differentiableAt (u := fun _ => Pi.single i 1) (by fun_prop)]
  simpa using (hy.contDiffAt.isSymmSndFDerivAt le_rfl).eq (Pi.single i 1) (Pi.single j 1)

lemma iteratedCoordinateDerivative_coordinateDerivative (h : AnalyticAt ℂ f x) (w) (i) :
    iteratedCoordinateDerivative w (coordinateDerivative i f) =ᶠ[𝓝 x] coordinateDerivative i (iteratedCoordinateDerivative w f) := by
  induction w with
  | nil => exact .rfl
  | cons j w ih => exact (coordinateDerivative_congr ih j).trans (coordinateDerivative_comm (analyticAt_iteratedCoordinateDerivative h w) j i)

end

lemma deriv_withLineCoordinate (x : ι → ℂ) (z) :
    deriv (withLineCoordinate x) z = Pi.single none 1 := by
  funext i
  have e := DFunLike.congr_fun (fderiv_apply (analyticAt_withLineCoordinate x z).differentiableAt i) 1
  change deriv (fun t => withLineCoordinate x t i) z = deriv (withLineCoordinate x) z i at e
  rw [← e]
  cases i <;> simp [withLineCoordinate]

lemma coordinateDerivative_withLineCoordinate (x : ι → ℂ) (i : ι) :
    coordinateDerivative i (fun y => withLineCoordinate y 0) x = Pi.single (some i) 1 := by
  unfold coordinateDerivative
  funext j
  have e := DFunLike.congr_fun (fderiv_apply (nashAt_withLineCoordinate_zero x).differentiableAt j) (Pi.single i 1)
  refine e.symm.trans ?_
  cases j with
  | none => simp [withLineCoordinate]
  | some j =>
    let L : (ι → ℂ) →L[ℂ] ℂ := .proj j
    change fderiv ℂ L x _ = _
    rw [L.fderiv]; simp [L, Pi.single_apply]

lemma coordinateDerivative_comp_withLineCoordinate {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]
    {v : (Option ι → ℂ) → R} (h : AnalyticAt ℂ v (withLineCoordinate x 0)) (i : ι) :
    coordinateDerivative i (fun y => v (withLineCoordinate y 0)) x = coordinateDerivative (some i) v (withLineCoordinate x 0) := by
  unfold coordinateDerivative
  erw [fderiv_fun_comp (f := fun y => withLineCoordinate y 0) x h.differentiableAt (nashAt_withLineCoordinate_zero x).differentiableAt]
  rw [ContinuousLinearMap.comp_apply]
  exact congrArg _ (coordinateDerivative_withLineCoordinate x i)

variable [Fintype e]

section
variable {v : (Option ι → ℂ) → e → ℂ}

/-- Taylor series of a row along the axis with parameter multiplied by `b`. -/
def axisTaylorSeries (x : ι → ℂ) (b : ℕ) (v : (Option ι → ℂ) → e → ℂ) : e → PowerSeries ℂ :=
  taylorSeriesRow (fun z => v (withLineCoordinate x (b * z)))

omit [Fintype ι] [DecidableEq ι] [Fintype e] in
lemma constant_axisTaylorSeries (b) (v : (Option ι → ℂ) → e → ℂ) :
    Osculation.constant (axisTaylorSeries x b v) = v (withLineCoordinate x 0) := by
  rw [axisTaylorSeries, constant_taylorSeriesRow, mul_zero]

lemma derivative_axisTaylorSeries (h : AnalyticAt ℂ v (withLineCoordinate x 0)) (b : ℕ) (i : e) :
    derivative (axisTaylorSeries x b v i) = C (b:ℂ) * axisTaylorSeries x b (coordinateDerivative none v) i := by
  rw [axisTaylorSeries, axisTaylorSeries, taylorSeriesRow, taylorSeriesRow, ← taylorSeries_deriv, ← taylorSeries_const_mul]
  apply taylorSeries_congr
  have t : Tendsto (fun z : ℂ => withLineCoordinate x (b*z)) (𝓝 0) (𝓝 (withLineCoordinate x 0)) := by
    refine (analyticAt_withLineCoordinate x 0).continuousAt.tendsto.comp (f := fun z : ℂ => b*z) ?_
    simpa using (tendsto_id (x := 𝓝 (0:ℂ))).const_mul (b:ℂ)
  filter_upwards [t.eventually h.eventually_analyticAt] with z hz
  let L : (e → ℂ) →L[ℂ] ℂ := .proj i
  have g : HasDerivAt (fun z : ℂ => withLineCoordinate x (b*z)) ((b:ℂ) • (Pi.single none 1)) z := by
    have g := (analyticAt_withLineCoordinate x (b*z)).differentiableAt.hasDerivAt.scomp z
      ((hasDerivAt_id' z).const_mul (b:ℂ))
    rw [deriv_withLineCoordinate, mul_one] at g
    exact g
  have eq := (L.hasFDerivAt.comp_hasDerivAt z (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt z g)).deriv
  rw [map_smul, map_smul] at eq
  exact eq

lemma coeff_axisTaylorSeries (h : AnalyticAt ℂ v (withLineCoordinate x 0)) (b : ℕ) (d : ℕ) :
    coeff d ∘ axisTaylorSeries x b v =
      ((b:ℂ)^d / d.factorial) • iteratedCoordinateDerivative (List.replicate d none) v (withLineCoordinate x 0) := by
  induction d generalizing v with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_self (by simp), one_smul]
    rw [coeff_zero_eq_constantCoeff]
    exact constant_axisTaylorSeries _ _
  | succ d ih =>
    rw [List.replicate_succ, iteratedCoordinateDerivative_cons, ← (iteratedCoordinateDerivative_coordinateDerivative h _ _).eq_of_nhds]
    funext i
    have he := congrArg (coeff d) (derivative_axisTaylorSeries h b i)
    rw [coeff_derivative, coeff_C_mul] at he
    have h' := congrFun (ih (analyticAt_coordinateDerivative h none)) i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h' ⊢
    rw [h'] at he
    apply mul_right_cancel₀ (show (d:ℂ)+1 ≠ 0 by exact_mod_cast d.succ_ne_zero)
    rw [he, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp

end

end OAI.NumberTheory.Transcendence.IteratedPeriods
