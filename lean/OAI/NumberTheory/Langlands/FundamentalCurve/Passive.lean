module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BrLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.TwistAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Local.HBLocal
public import OAI.NumberTheory.Langlands.ShapeBatch

/-!
# Passive neutral coefficient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open scoped Ac

variable {R : Arith} {w : ℝ}

/-- Tensor a passive coefficient on the left. -/
@[implicit_reducible]
def _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.pad (H : HB R w) (P : R.Bundle) : HB R w where
  E := P.tensor H.E
  pkt x t := .tensor ⊤ (H.pkt x t)
  head t := aid _ ⊗ₐ H.head t
  rot ζ := aid _ ⊗ₐ H.rot ζ

@[implicit_reducible] def Axes.pad (H : Axes R) (P : R.Bundle) : Axes R :=
  fun w => (H w).pad P

/-- Carry a two-axis packet across padding by interleaving. -/
def duo {C : Ac} [Abel C] [Tensor C] {X Y : C} (P : C) (U : Sb (X ⊗ₒ Y)) :
    Sb ((P ⊗ₒ X) ⊗ₒ (P ⊗ₒ Y)) :=
  (tInterchange P P X Y).hom.push (.tensor ⊤ U)

def BrPkt.pad {H : Axes R} (D : BrPkt H) (P : R.Bundle) : BrPkt (H.pad P) :=
  fun w z q e => duo _ (D w z q e)

/-- Suitability of padding for all the horizontal-axis laws. -/
structure Padding (B : Base) (P : B.R.Bundle) : Prop where
  law {w : ℝ} {H : HB B.R w} : H.Law → (H.pad P).Law
  local_law {w : ℝ} {H : HB B.R w} : HB.Local B H → HB.Local B (H.pad P)
  bracket {H : Axes B.R} {D : BrPkt H} :
    BrLaw (B := B) H D → BrLaw (B := B) (H.pad P) (D.pad P)
  twist {w : ℝ} {H : HB B.R w} {G : Type} [Finite G] {S : SectorRay B G} :
    H.Law → S.Good → ∀ c,
      ((H.pad P).twist S c).form = (P.tensor (H.twist S c)).form
  ret {H : Axes B.R} {G : Type} [Finite G] {S : SectorRay B G} {σ : Set Nat.Primes} :
    (∀ w, 0 ≤ w → (H w).Law) → S.Good → ReturnI H S σ →
      ReturnI (H.pad P) S σ

class PassiveAPI : Prop where
  pad {B : Base} [B.Valid] {P : B.R.Bundle} : P.Neutral → P.rank = 1 → Padding B P

/-- Uniqueness of the translated gauge, used to derive twist compatibility. -/
def GaugeUnique (B : Base) : Prop :=
  ∀ {w : ℝ} {H : HB B.R w} {G : Type} [Finite G] {S : SectorRay B G},
    H.Law → S.Good → ∀ {c L K}, H.Gauge S c L → H.Gauge S c K → L = K

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
