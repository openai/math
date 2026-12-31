module

public import OAI.NumberTheory.Langlands.Price.IntegralRead
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-! # Central reading in an integer phase -/

public section
namespace OAI.NumberTheory.Langlands.Price

variable {C : TriCat.{0}} {P : Price C}

lemma Zeroth.central {W : Ac.{0}} [Abel W] [Measured W]
    {H : AF C.ac W} (h : P.Zeroth H) (x) :
    len W (H (C.pack x)) = P.r (-1/2) x := by
  let := h.integral.iMeasured
  rw [h.length,← h.integral.iMeasured_zeroth.length]
  change P.sine _ (P.H _ x) = _
  rw [sine_apply]
  rfl

lemma IsIntegral.black (h : P.IsIntegral) : P.r 0 = 0 := by
  funext x
  let y := P.H 0 x
  have t : P.Icc 1 1 y.1 := by
    have z := y.2
    simp only [zero_add] at z
    refine ⟨?_,z.2⟩
    simpa using h 0 y.1 (by simpa using z.1)
  change turnIm 0 (P.Z y.1) = 0
  rw [P.pure_Z t, turnIm, neg_zero, ray_zero, ray_one]
  simp

end OAI.NumberTheory.Langlands.Price
