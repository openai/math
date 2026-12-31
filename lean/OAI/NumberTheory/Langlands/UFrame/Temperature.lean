module
public import OAI.NumberTheory.Langlands.UFrame.ReservoirFee
import all OAI.NumberTheory.Langlands.UFrame.ReservoirFee

public section
namespace OAI.NumberTheory.Langlands.UFrame

variable [Serre.Available.{0}] {I : Type} {U : UFrame I} {P : I → Cloud} {w : ℝ}
  {D : TriCat.{0}} {Q : Price D} {p : ℝ}
  {u : AF (U.tank P w).cat (Q.heart p)} {c d : ℝ} {X : D}

lemma cool_iff : Cool u c X ↔ ∀ d, 0 < d → ∃ φ, GaugeFee u d φ ∧ φ X ≤ c * d := .rfl

lemma hot_iff : Hot u d X ↔ ∃ φ, GaugeFee u d φ ∧ φ X = 2 * Q.mass X := .rfl

end OAI.NumberTheory.Langlands.UFrame
