module

public import OAI.NumberTheory.Langlands.PNT.ChebStep.Price
public import OAI.NumberTheory.Langlands.PNT.HeckeVP.HeckeRegion
public import OAI.NumberTheory.Langlands.PNT.ThetaIntegral.ThetaIntegral
public import OAI.NumberTheory.Langlands.WeilFormula.WeilAPI
import OAI.NumberTheory.Langlands.PNT.EulerEst.Certify
import OAI.NumberTheory.Langlands.HeckeChar.EulerGrowth
import OAI.NumberTheory.Langlands.FiniteOrder
import OAI.NumberTheory.Langlands.EulerData.Algebra

/-!
# Sharp PNT inputs from the critical line
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.ChebStep

open Langlands

open EulerEst Real
open scoped Classical

private theorem shifts {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    (χ : LocalChar K) (h : IsOfFinOrder χ) {z} (hz : z ∈ χ.shifts) :
    ‖z‖ ≤ 1 := by
  obtain ⟨hp,hw⟩ := χ.isOfFinOrder_iff_arch.mp h
  by_cases d : absDegree K = 1
  · rcases χ.weight_of_real d with e|e <;>
      simp [LocalChar.shifts,LocalChar.shift,hp,d,e] at hz <;> simp [hz]
  · simp [LocalChar.shifts,LocalChar.shift,hp,d,hw.resolve_left d] at hz
    rcases hz with rfl|rfl <;> simp

theorem sharpInput [GlobalTate] [Hadamard]
    (g : ∀ (F : Type) [Field F] [NumberField F] (η : HeckeChar F),
      IsOfFinOrder η → OnLine η.euler) : SharpInput where
  finite F _ _ η h := by
    refine ⟨HeckeVP.admissible_fin h, g _ _ h, η.card_shifts.le, fun μ hm => ?_⟩
    obtain ⟨v,hv⟩ := η.euler.mem_shifts.mp hm
    exact shifts _ (η.isOfFinOrder_localComponent h v.toPlace) hv

local notation "D" => HeckeChar.euler (1 : HeckeChar ℚ)

private theorem zeta (g : SharpInput) : Admissible D 1 ∧ OnLine D := by
  obtain ⟨a,b,-⟩ := g.finite ℚ 1 .one
  exact ⟨by simpa using a,b⟩

theorem SharpInput.prime [EulerPNT] (g : SharpInput) : SharpPrimeTheorem :=
  HeckeVP.sharp (zeta g).1 (zeta g).2

theorem SharpInput.integral [Hadamard] [WeilFormula] (g : SharpInput) : ThetaIntegral where
  bound := by
    obtain ⟨a,b⟩ := zeta g
    obtain ⟨_,_,hc⟩ := certify a
    obtain ⟨B,hB,h⟩ := hc.integrated b
    refine ⟨B,hB,fun T hT => ?_⟩
    specialize h T hT
    simp_rw [theta, weight_zero, HeckeVP.theta_eq] at h
    rwa [intervalIntegral.integral_ofReal, Nat.cast_one, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at h

end OAI.NumberTheory.Langlands.PNT.ChebStep
