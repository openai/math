module

public import OAI.NumberTheory.Langlands.LatticeModifications.AirportProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.WindowLaw.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalComparison
public import OAI.CategoryTheory.Langlands.RepeatRealizationKit.RepeatRealization
import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.OC.RealizationRank

/-! Applying the airport construction. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.AirportProof

open ArithmeticGeometry.Langlands CategoryTheory.Langlands

open ArithmeticIntersections Arith

private theorem sizes (B : Base) [B.Valid] [Full B.R] [SlopeTensor B.R]
    (r : ℝ) (hr : 0 ≤ r) : ∃ X, len B.R.N X = r := by
  obtain ⟨_,⟨o⟩⟩ := B.ordinary
  obtain ⟨_, hx, e⟩ := (o.good ⊥).neutral_all_ranks r hr
  exact ⟨hx.inN, e⟩

public theorem assemble
    [GenericKit.{0}] [Low.Road] [WindowDescentAPI] [PortableRepairAPI]
    [Serre.Available.{0}] [LocalLimitsKit.{0,0}] [WindowLimitsKit.{0,0}]
    [RepeatRealizationKit.{0}] [Ocarina.WindowLaw]
    [∀ R : Arith, SlopeTensor R] [EvalSimplex] [ReversalAPI] :
    AirportAPI where
  airport B _ _ _ p _ e := by
    let := Place.Comparison.proved (B.prime p)
    obtain ⟨_,⟨r⟩⟩ := exists_reversal B.R
    obtain ⟨_,a⟩ := (r.reflects (B.prime p)).exists_agrees
    let m := (r.reflects (B.prime p)).mirror a
    let := m.star
    let := m.windowTensor
    let U := UFrame.omega.prod UFrame.omega
    apply airport_at e (.reflect r a) U (.prod ..) _ (sizes B)
      (RepeatRealizationKit.real_at _ e.asLocal)
    let := U.evalLimit_subsingleton e.asLocal
    intro _ _ _ _ _ _ _ _ _ g w hw
    exact Ocarina.WindowLaw.rote g hw
      (Ocarina.WindowLaw.passive (B.prime p) e U hw)

end OAI.NumberTheory.Langlands.LatticeModifications.AirportProof
