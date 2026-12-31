module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.ReadingDecode
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.ReadingSign
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.HarmonicCoeff
public import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Reading Satake at retained places (Paper 2)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading

open Complex

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

variable (H : Harmonic K) (A : HilbRep (ZF K ι)) (v : FinPlace F)

/-- Twist of the coefficient by the sign specified by `v`. -/
abbrev twist : HilbRep (ZF K ι) where
  V := A
  ρ := {
    toFun := fun z => sign v (ZF.gal K ι z) • A.ρ z
    map_one' := by simp
    map_mul' := by intros; simp [smul_smul, mul_comm] }
  continuous_ρ x := ((sign v).continuous.comp (ZF.gal K ι).continuous).smul (A.continuous_ρ x)

lemma twist_apply (z) : (twist A v).ρ z = sign v (ZF.gal K ι z) • A.ρ z := rfl

lemma unitary_twist (h : A.Unitary) : (twist A v).Unitary := by
  intro z x
  rw [twist_apply]
  change ‖sign v _ • A.ρ z x‖ = _
  rw [norm_smul, h]
  rcases sign_cases v (ZF.gal K ι z) with e|e <;> simp [e]

variable [FiniteDimensional ℂ A]

/-- Dimension of time-pull eigenspace of exponent `1/2 + it`. -/
def freq (t : ℝ) : ℕ :=
  Module.finrank ℂ ((H.flow 1 (KF K ι) A).exponent (1/2 + I * t))

variable [Stabilizers K]

/-- The reading law for a harmonic realization. -/
class Law : Prop where
  reads {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (A : HilbRep (ZF K ι)) [FiniteDimensional ℂ A] (v : FinPlace F) :
    A.Unitary → goodAt K ι v {k | A.ρ (1,k) = 1} → ∀ {z}, z ∈ frobs K ι v →
      decode v (freq H A) (freq H (twist A v)) =
        (A.ρ z⁻¹).toLinearMap.charpoly.roots

/-- Paper 2, fc:standard:atoms. We take `A` to be the coefficient (i.e., dual of the
row `X`), so Satake means roots for `A` at the inverse of any arithmetic Frobenius. -/
lemma decodes [Law H] (hu : A.Unitary) (hg : goodAt K ι v {k | A.ρ (1,k) = 1})
    {z} (hz : z ∈ frobs K ι v) :
    decode v (freq H A) (freq H (twist A v)) = (A.ρ z⁻¹).toLinearMap.charpoly.roots :=
  Law.reads A v hu hg hz

end OAI.NumberTheory.Langlands.FundamentalCurve.Reading
