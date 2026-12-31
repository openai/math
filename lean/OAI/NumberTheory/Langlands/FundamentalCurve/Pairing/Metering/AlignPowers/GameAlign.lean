module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Aligns
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrdersCurve
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Board
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Divisor

/-!
# Alignment target needed for attainment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions CompactlySupported

variable {k : Type} [Field k] [Points k] {K : Kit k}

/-- Equal weights imply alignment on the enlarged-site ordinary chart. -/
def Metering.AlignPowers (m : Metering K) (d₀ : C_c(K.G.Pt, ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ (P : Permission K.G.Z) t p, wtT K.H.quat t = wtP K.H d₀ P p →
    Aligned (K.g.powerOrders false K.s true P) (K.g.board false true _)
      (K.full (K.ord P.n)) m t p

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
