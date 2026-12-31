module

public import OAI.NumberTheory.Langlands.AddCharacter.GlobalFourier
public import OAI.NumberTheory.Langlands.PureSB
public import OAI.NumberTheory.Langlands.AdeleModulus
import OAI.NumberTheory.Langlands.PureScalar
import OAI.NumberTheory.Langlands.AdeleDomain
import OAI.NumberTheory.Langlands.TensorFourier
import OAI.NumberTheory.Langlands.FourierChange
import OAI.NumberTheory.Langlands.AdelicScale

/-!
# Adelic Poisson summation for scalars
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open _root_.MeasureTheory Adele

namespace AddCharacter

variable (ψ : AddCharacter (Adele K))

theorem fourierGlobalVec_unit (f : Adele K → ℂ) :
    ψ.fourierGlobalVec (fun x => f (x ())) = fun y => ψ.fourierGlobal f (y ()) := by
  funext y
  simp only [fourierGlobalVec, fourierGlobal, fourierVecWith, fourierWith,
    dotProduct, Fintype.sum_unique]
  exact (measurePreserving_funUnique (Adele.haar K) Unit).integral_comp'
    (fun z => (ψ (z * y ()) : ℂ) * f z)

theorem fourierGlobal_mul (f : Adele K → ℂ) (x : Idele K) (y : Adele K) :
    ψ.fourierGlobal (fun z => f (z * x)) y =
      ((Idele.modulus K x : ℝ) : ℂ)⁻¹ * ψ.fourierGlobal f (y * x⁻¹) := by
  simp_rw [mul_comm _ (x : Adele K), mul_comm y]
  exact ψ.fourierWith_mul _ _ _ _

end AddCharacter

namespace IsPureScalarSB

variable {f : (v : Place K) → v.Comp → ℂ} {ψ : AddCharacter (Adele K)}

theorem fourier (hf : IsPureScalarSB f) (hψ : ψ.IsGlobal) :
    IsPureScalarSB (fun v => (ψ.loc v).fourier (f v)) := by
  have h := (hf.eval_unique ()).fourier hψ
  simp only [AddCharacter.fourierVec_unique] at h
  exact isPureScalarSB_of_eval_unique () h

theorem fourierGlobal (hf : IsPureScalarSB f) (hψ : ψ.IsGlobal) :
    ψ.fourierGlobal (tensorScalar f) =
      tensorScalar (fun v => (ψ.loc v).fourier (f v)) := by
  funext y
  have h := (hf.eval_unique ()).fourierGlobalVec hψ
  simp only [AddCharacter.fourierVec_unique] at h
  exact (congrFun (ψ.fourierGlobalVec_unit (tensorScalar f)).symm (fun _ => y)).trans
    (congrFun h (fun _ => y))

theorem summable_diagonal (hf : IsPureScalarSB f) :
    Summable (fun a => tensorScalar f (algebraMap K _ a)) :=
  (Equiv.funUnique Unit K).summable_iff.mp (hf.eval_unique ()).summable_diagonal

theorem poisson_global (hf : IsPureScalarSB f) (hψ : ψ.IsGlobal) :
    ∑' a, tensorScalar f (algebraMap K _ a) =
      ∑' a, ψ.fourierGlobal (tensorScalar f) (algebraMap K _ a) := by
  rw [hf.fourierGlobal hψ, ← (Equiv.funUnique Unit K).tsum_eq]
  conv_rhs => rw [← (Equiv.funUnique Unit K).tsum_eq]
  have h := (hf.eval_unique ()).poisson hψ
  simp only [AddCharacter.fourierVec_unique] at h
  exact h

theorem precomp_mul (hf : IsPureScalarSB f) (x : Idele K) :
    IsPureScalarSB (fun v y => f v (y * x v)) := by
  constructor
  · intro v
    simp_rw [mul_comm _ (x v : v.Comp)]
    exact (hf.isLocalSB v).comp_mul_unit (x v)
  · filter_upwards [hf.standard, x.val.eventually, x⁻¹.val.eventually] with v hv hx hx'
    funext y
    have he : y * x v ∈ v.ring ↔ y ∈ v.ring :=
      ⟨fun h => by simpa using v.ring.mul_mem h hx', fun h => v.ring.mul_mem h hx⟩
    classical
    simp [hv, Set.indicator, he]

theorem summable_mul (hf : IsPureScalarSB f) (x : Idele K) :
    Summable (fun a => tensorScalar f (algebraMap K _ a * x)) :=
  (hf.precomp_mul x).summable_diagonal

theorem poisson_mul (hf : IsPureScalarSB f) (hψ : ψ.IsGlobal) (x : Idele K) :
    ∑' a, tensorScalar f (algebraMap K _ a * x) =
      (Idele.modulus K x : ℝ)⁻¹ * ∑' a,
        tensorScalar (fun v => (ψ.loc v).fourier (f v)) (algebraMap K _ a * x⁻¹) := by
  refine ((hf.precomp_mul x).poisson_global hψ).trans ?_
  rw [Complex.ofReal_inv, ← tsum_mul_left, ← hf.fourierGlobal hψ]
  exact tsum_congr fun _ => ψ.fourierGlobal_mul (tensorScalar f) x _

end IsPureScalarSB
end OAI.NumberTheory.Langlands
