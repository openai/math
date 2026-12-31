module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.AllTests
public import OAI.NumberTheory.Langlands.UnitaryDualUnit
public import OAI.Analysis.Langlands.FourierDefs
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.SubMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pole term for character tests
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Analysis.Langlands MeasureTheory.Langlands

open TimeGroup _root_.MeasureTheory

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- The pole multiplier for an irreducible compact type. -/
public lemma homDim_triv (ρ : UDual K) [Decidable (ρ = 1)] :
    (1 : FRep ℂ K).homDim ρ.rep = if ρ = 1 then 1 else 0 :=
  ((UDual.rep_one.symm.trans (1 : UDual K).val.rep_iso).homDim ρ.val.rep_iso).trans
    (URep.Class.mult_val _ _)

@[expose] public noncomputable def poleDensity (x : ℝ) : ℂ :=
  Complex.exp (x / 2) + Complex.exp (-x / 2)

public lemma poleDensity_continuous : Continuous poleDensity := by
  unfold poleDensity; fun_prop

public lemma poleDensity_laplace {h : ℝ → ℂ} (hd : Continuous h) (hc : HasCompactSupport h) :
    (∫ x, poleDensity x * h x) = laplace h (1/2) + laplace h (-1/2) := by
  have hi (s : ℂ) : Integrable (fun x : ℝ ↦ Complex.exp (s * x) • h x) volume :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hc.smul_left (f := fun x : ℝ ↦ Complex.exp (s * x)))
  rw [laplace, laplace, ← integral_add (hi _) (hi _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [poleDensity, add_mul, smul_eq_mul]
  ring_nf

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

public lemma poleIntegral_density (f : TimeGroup K → ℂ) :
    poleIntegral f = ∫ z, poleDensity z.1.toAdd * f z ∂kappa K := rfl

public lemma integral_char_homDim (ρ : UDual K) :
    (∫ k, ρ.char k ∂haarProb K) = ((1 : FRep ℂ K).homDim ρ.rep : ℂ) := by
  classical
  rw [homDim_triv]
  simpa using ρ.char_orthonormal 1

public lemma poleIntegral_char (ρ : UDual K) {h : ℝ → ℂ} (hd : Continuous h)
    (hc : HasCompactSupport h) :
    poleIntegral (fun z ↦ h z.1.toAdd * ρ.char z.2) =
      ((1 : FRep ℂ K).homDim ρ.rep : ℂ) * (laplace h (1/2) + laplace h (-1/2)) := by
  rw [poleIntegral_density, ← integral_char_homDim, ← poleDensity_laplace hd hc, mul_comm]
  simp only [← mul_assoc]
  exact integral_prod_mul (μ := volume) (fun y : Multiplicative ℝ ↦
    poleDensity y.toAdd * h y.toAdd) _

public lemma poleIntegral_sub (H : OpenSubgroup K) (f : TimeGroup H → ℂ) :
    poleIntegral f = (H.index : ℂ) * poleIntegral (extend H f) := by
  rw [poleIntegral_density, poleIntegral_density, ← subMeasure_kappa,
    integral_subMeasure, nsmul_eq_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases h : z.2 ∈ H
  · obtain ⟨y,rfl⟩ := (mem_range_incl H z).mpr h
    simp
  · simp [extend_eq_zero _ _ h]

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
