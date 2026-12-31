module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Envelope
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reckon

/-!
# Tiny fuel

Additional Peak chamber ingredients needed at an X-posed case, beyond
the generic Rally. The analytic assumption is a saturated visibility
lift for a suitable *fixed clearance coefficient* L, and the matching
asymptotic colength formula. These are specific to words of horizontal
rational-ray widths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny
set_option autoImplicit false

open Supply PIT Peak Wall Filter Topology

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B}

/-- Horizontal vector in global coordinates. -/
def step (x : Pod S B) : Qty := x.F.extend x.H

def yaw (v : Arena S B) (a : ℚ) : v.Yaw :=
  v.m.climb (Sway.const v.U a)

def filled (x y : Pod S B) (L a w : ℚ) : Qty :=
  (w+L*a) • step x + (L*a) • step y

variable {U : Lamps B}

def Burst (x y : Pod S B) (P : v.Envelope U) (k : ℚ → ℝ) (L a : ℚ) :=
  Iris.Flammable v.wheel x.F.slots y.F.slots (step x)
    (fun t j => P.plate t j a 0)
    ((L * a) • step x) ((L * a) • step y) (k a)

def area (P : v.Envelope U) : ℝ :=
  limUnder v.U.f fun t => ∑' j, P.area t j

def xst (x : Pod S B) := { x.wharf.st with pad := 0 }

/-- Price match on the tiny lift ray. Compare ordinary-plate prices.
Area is total (unscaled); each quote in its local density.

Zero padding here, even if the wage engine accepts wider challenges. -/
def Match (x y : Pod S B) (D : Duplex U x.P.Yaw) (P : v.Envelope U)
    (k : ℚ → ℝ) (L : ℚ) :=
  ∀ w : ℚ, 0 < w → ∃ c : ℝ, ∃ z : ℚ → ℝ,
    D.Quote (xst x) (w • step x) 0 c ∧
    (∀ᶠ a in 𝓝[>] (0:ℚ), ∀ j : v.Pick,
      (P.office j).duo.Quote v.st (filled x y L a w) (yaw v a) (z a)) ∧
    Tendsto (fun a => area P * z a / k a) (𝓝[>] (0:ℚ)) (𝓝 c)

def Fuel (p : Duo x y v) (D : Duplex U x.P.Yaw) (P : v.Envelope U)
    (k : ℚ → ℝ) :=
  ∃ L, p.C < L ∧
    (∀ᶠ a in 𝓝[>] (0:ℚ), Burst x y P k L a) ∧
    Match x y D P k L

structure Space (x y : Pod S B) (v : Arena S B) : Prop where
  left : x.wharf.st.s = v.wheel.s
  right : y.wharf.st.s = v.wheel.s
  slot : HasRole v.wheel.U fun i => v.wharf.roles i \ x.wharf.roles i

def office (x : Pod S B) (v : Arena S B)
    (D : Duplex U x.P.Yaw) : Office B x.P.Yaw :=
  { lamp := U, mask := v.mask, duo := D }

/-- Stock, annual reader validity and quoting for the bare yaw
and peak pickers. -/
structure Awards (x : Pod S B) (D : Duplex U x.P.Yaw)
    (P : v.Envelope U) : Prop where
  stock : WellStocked v.wheel.U v.wheel.K v.F
  pad : 0 ≤ x.wharf.st.pad
  unary : (office x v D).Laws x.edict
  reckon : Reckons (xst x) U
  high (w) : x.F.White w → OrdLE (xst x) w ⊤ (D.hi 0)
  low (w) : x.F.White w → OrdLE (xst x) w (D.lo 0) (Plate.push ⊤ U.τ)
  polish : P.Polish
  reckons (k) : Reckons v.st (P.lamp k)

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
