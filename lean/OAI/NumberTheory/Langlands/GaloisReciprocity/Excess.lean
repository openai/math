module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Pay
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Excess laws

P8 §72.10 and slope tails of §72.3 (in a slightly stronger form).
`Surface.Excess` is specification of the laws. They use uniformity
in passive extension for semicontinuity at prefixes; one should not
assume they hold at arbitrary abstract surfaces.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {K : Sky}

/-- Cost in `X` of a scalar prefix `Z`. Same side. Actual energy term
(possibly infinite), allowing even irregular prefixes. -/
def Shape.scalarBill (X Z : Shape K) : EReal :=
  ↑(K.energy Z.thick) + ↑((X.otherMass - Z.otherMass) * Z.mass : ℝ)

namespace Surface

variable {S : Static} (F : Surface K S)

/-- Extension of a top scalar slope estimate to predicates, plus
monotonicity of excess giving a cost bound on reduced flags. -/
structure Excess : Prop where
  /-- Monotonicity of excess for a cut. -/
  bill_le {X Y : Shape K} (m : X.Starts Y) (hX : X.Regular) (hY : Y.Regular)
      {A} (x : F.board.Cut A) :
    (F.fee X).bill ((F.reduce X).cut x) ≤ (F.fee Y).bill ((F.reduce Y).cut x) +
      ↑((X.energy - Y.energy) * rk x : ℝ)
  /-- Integrated monotonicity of excess. -/
  pay_le {X Y : Shape K} (m : X.Starts Y) (hX : X.Regular) (hY : Y.Regular)
      {A} {x : F.board.Flag A} (hb : x.Bounded) :
    (F.fee X).pay ((F.reduce X).flag x) ≤ (F.fee Y).pay ((F.reduce Y).flag x) +
      ↑((X.energy - Y.energy) * x.mean : ℝ)
  /-- Slope lower bound near top, from scalar prefixes. -/
  slope {X : Shape K} (hX : X.Regular) (hm : 0 < X.mass)
      {c : ℝ} (hc : 0 ≤ c)
      (scalar : ∀ Z : Shape K, Z.Starts X → Z.side = X.side →
        (X.energy - c * (1 - Z.mass / X.mass) ^ (3/4 : ℝ) : ℝ) ≤ X.scalarBill Z)
      {A} (w : (F.slot X).Cut A) :
    (X.energy - c * (1 - rk w) ^ (3/4 : ℝ) : ℝ) ≤ (F.fee X).bill w

end Surface
end OAI.NumberTheory.Langlands.GaloisReciprocity
