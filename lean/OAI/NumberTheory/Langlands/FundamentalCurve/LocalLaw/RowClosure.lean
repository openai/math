module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Row
import OAI.GroupTheory.Langlands.FourierTrig
import OAI.NumberTheory.Langlands.UDual.Schur

/-!
# Supply row Fourier interface
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open GroupTheory.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory
open scoped Analysis.Langlands.Frobenius

public theorem rowPW (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] : RowPW G where
  pos X := X.dim_pos
  schur X := X.scalar_of_commute
  ext := by
    intro f g cf cg h
    borelize G
    let lift (f : G → ℝ) (c : Continuous f) : C(G, ℂ) :=
      ⟨fun x => Complex.ofReal (f x⁻¹), Complex.continuous_ofReal.comp (c.comp continuous_inv)⟩
    have eq (X : UDual G) (f : G → ℝ) (c : Continuous f) :
        X.fourier (lift f c) = row X f := by
      have k : Continuous (fun x => f x • X.ρ x) := c.smul X.urep.continuous_ρ
      calc
        _ = ∫ x, f x⁻¹ • X.ρ x⁻¹ ∂haarProb G := by
          simp [UDual.fourier, URep.fourier, lift]
        _ = _ := by
          rw [← haar_cen_integral (show Continuous (fun x => f x⁻¹ • X.ρ x⁻¹) from
            k.comp continuous_inv)]
          exact haar_cen_inv k
    have e : lift f cf = lift g cg :=
      ext_of_fourier fun X => (eq X _ cf).trans ((h X).trans (eq X _ cg).symm)
    ext x
    simpa [lift] using congrArg (fun L : C(G, ℂ) => L (x⁻¹)) e

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
