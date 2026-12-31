module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski.Square
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski.Moment

/-!
# Wronskian certificates (two:p:rank)
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

/-- The Wronskian rows extend (by the remaining rows) to a basis. -/
theorem wr_basis {S : Type} [CommRing S] (r : ℕ) (u : S) :
    (wr r r u).det = 1 :=
  Wronski.det_wr r u

theorem wronskiAPI : WronskiAPI where
  full h u := Wronski.full_wr h u
  cert f P s _ hp cert _ u hu := Wronski.moment f P s hp cert u hu

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
