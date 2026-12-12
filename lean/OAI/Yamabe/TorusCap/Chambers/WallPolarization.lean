module

public import OAI.Yamabe.TorusCap.ResonanceCubic
public import OAI.Yamabe.Monopole.AdjointPolarization
public import OAI.Yamabe.Monopole.SpinorPolarization
public import OAI.Yamabe.ComplexStructures
import OAI.Yamabe.Monopole.CharacterIdentities

/-!
Auxiliary complex structures determine the signs of the finite rows at a rank-one wall.
-/

namespace OAI

public noncomputable section
namespace Yamabe.TorusCap.Chambers.Wall

open Yamabe.Monopole

variable (u : Wall)

/-- Complex structure for a row, by weight on the resonant axis. -/
def wallStructure (a : ℤ) : ComplexStructure ℂ :=
  if a < 0 ∨ (a = 0 ∧ upper u.t u.axis = false) then -ComplexStructure.I else ComplexStructure.I

theorem wallStructure_cases (a : ℤ) :
    u.wallStructure a = ComplexStructure.I ∨ u.wallStructure a = -ComplexStructure.I := by
  unfold wallStructure
  split
  · exact .inr rfl
  · exact .inl rfl

theorem wallStructure_apply {a : ℤ} (h : a ≠ 0) (z : ℂ) :
    u.wallStructure a z = (if a < 0 then -Complex.I else Complex.I) * z := by
  by_cases ha : a < 0 <;> simp [wallStructure, h, ha]

theorem wallStructure_lower (z : ℂ) :
    u.wallStructure (u.lower.coeff u.axis.castSucc) z = u.lower.polarizationFactor * z := by
  cases he : upper u.t u.axis <;> simp [wallStructure, Axis.coeff, Axis.polarizationFactor,
    lower, LowModes.lowerAxis, he]

private theorem wallStructure_upper (a : ℤ)
    (h : 0 ≤ if upper u.t u.axis then a else -a) :
    u.wallStructure a = -u.wallStructure (u.lower.coeff u.axis.castSucc) := by
  cases he : upper u.t u.axis with
  | false =>
    have ha : a < 0 ∨ a = 0 := by simpa [he, ← le_iff_lt_or_eq] using h
    norm_num [wallStructure, lower, LowModes.lowerAxis, Axis.coeff, he, ha]
  | true =>
    have ha : ¬a < 0 := by simpa [he] using h
    norm_num [wallStructure, lower, LowModes.lowerAxis, Axis.coeff, he, ha]
    exact ComplexStructure.ext fun z => by simp

theorem wallStructure_near (i j : Fin u.n) (hi : i.val + 1 = j.val) :
    u.wallStructure ((u.weight i).coeff u.axis.castSucc) =
      -u.wallStructure (u.lower.coeff u.axis.castSucc) ∧
    u.wallStructure ((u.weight j).flip.coeff u.axis.castSucc) =
      -u.wallStructure (u.lower.coeff u.axis.castSucc) := by
  rw [Weight.coeff_flip, Pi.neg_apply, u.axial, u.axial]
  have hn := u.n_valid
  constructor <;> apply wallStructure_upper <;>
    split <;> simp only [one_mul, neg_mul] <;> omega

private theorem wallStructure_C (w : Weight) (hw : w.coeff 2 ≠ 0) (z : ℂ) :
    u.wallStructure (w.coeff 2) z = w.polarizationFactor * z := by
  rw [u.wallStructure_apply hw]
  rcases w with ⟨⟨a, b, c⟩⟩ | ⟨⟨a, b, d⟩⟩
  · fin_cases c <;> simp [Weight.coeff, Weight.polarizationFactor]
  · simp [Weight.coeff] at hw

theorem wallStructure_special (hs : u.IsThirdAxisDoublet) (k : Fin (u.n + 1)) (i : Fin u.n) (z : ℂ) :
    u.wallStructure ((u.discard k i).coeff u.axis.castSucc) z = (u.discard k i).polarizationFactor * z := by
  have hn := hs.2
  have ha : u.axis.castSucc = 2 := by rw [hs.1]; rfl
  rw [ha]
  apply wallStructure_C
  rw [← ha]
  have hx : (u.weight i).coeff u.axis.castSucc ≠ 0 := by
    rw [u.axial]
    split <;> simp only [one_mul, neg_mul] <;> omega
  unfold discard
  split
  · rw [Weight.coeff_flip, Pi.neg_apply]
    exact neg_ne_zero.mpr hx
  · exact hx

end Yamabe.TorusCap.Chambers.Wall

end

end OAI
