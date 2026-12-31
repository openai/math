module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Fan
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz

/-! # Perturbed contact volumes -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan

variable {R : Roster} {S : Shape R}

/-- Varying calibrated number for perturbed classes on the yacht.
Inputs: width prices, coefficients subtracting the direction lines,
and aperture. When the second is dropped, the formula is explicit. -/
structure Dial (f : Fan S) where
  V : (S.Panel → ℝ) → (S.Panel → ℝ) → ℝ → ℝ
  continuous : Continuous (fun x : (_ → ℝ) × (_ → ℝ) × ℝ => V x.1 x.2.1 x.2.2)
  zero {Leg : Type} [Fintype Leg] (c : ClockData Leg) (e : c.Panel ≃ S.Panel)
    (dims : ∀ i, c.dim i = S.panelDim (e i)) (p) {j : ℝ} (hj : 0 ≤ j) :
    V p 0 j = c.contact (f.speed ∘ e) (S.signed p ∘ e) j

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan
