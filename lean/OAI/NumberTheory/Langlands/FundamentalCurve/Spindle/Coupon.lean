module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Receipt

/-!
# Coupon: one release input
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac ENNReal Matrix.Norms.Elementwise
open Var Mirror Entangle

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}
variable [Measured C] [LengthComplete C]

/-- One state's calibration realized by carrier data. -/
structure Coupon (b : Album S) (s : Leaf) {X : C}
    (l : Sleeve S X) (p : l.Band) (shift : Triple)
    (tok : b.Token l.s) (t : Fin l.n → Triple) (w : Plane → ℝ) : Prop where
  valid : l.Valid
  rides : b.rides tok l.F t w
  fallback : ∃ n, ∃ e : Fin n ≃ l.s.ι, b.rides tok (valid.sheet.greedy e) 0 0
  gAA x y : s.g (aFee x) (aFee y) = ∑ i, l.prob i *
    (fee p shift (l.slope i) x * fee p shift (l.slope i) y)
  gAB x y : s.g (aFee x) (bFee y) = ∑ i, l.prob i *
    (fee p shift (l.slope i) x * diag (t i) y)
  gBB x y : s.g (bFee x) (bFee y) = ∑ i, l.prob i *
    (diag (t i) x * diag (t i) y)
  correct : Correct ![M.a⁻¹,1] s
  eAA x y : s.e (aFee x) (aFee y) = l.sectorCost p shift x y
  eBB x y : s.e (bFee x) (bFee y) = 0
  wA x :
    (l.F.chainFuel l.s.reg (fun u => l.d (slotSq M p x) u + diag shift x * rk u)).toReal ≤
      len C X * s.w (aFee x)
  wB x : w x ≤ s.r (bFee x)

def coupons (b : Album S) : Set Leaf :=
  {s | ∃ (X : C) (l : Sleeve S X), ∃ p shift tok t w, Coupon b s l p shift tok t w}

def Album.Loaded (b : Album S) : Prop :=
  ∃ s a, 0 < a ∧ Spark s a ∧ s ∈ closure (convexHull ℝ (coupons b))

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
