module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Negative
public import OAI.NumberTheory.Langlands.FuelChainDefs
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Card

/-!
# Cells and calibration on a sleeve
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac ENNReal
open Var Mirror

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable [Measured C] [LengthComplete C]
variable {S : Stage M N C} {X : C}

namespace Sleeve

variable (l : Sleeve S X)

def prob (i : Fin l.n) := l.F.mass i / len C X

def plate (i : l.s.ι) := rk (l.s.sector i) / len C X

def slope (i : Fin l.n) : M.Sq l.s.slot :=
  (l.F.mass i)⁻¹ • (l.s.g (l.F.hi i) - l.s.g (l.F.lo i))

def mean : M.Sq l.s.slot :=
  (len C X)⁻¹ • l.s.g ⊤

def d (Y : M.Sq l.s.slot) (u : Sb X) : ℝ := M.eval (l.s.g u) Y

/-- Uncentered chain energy. -/
def width (Y : M.Sq l.s.slot) : ℝ≥0∞ :=
  l.F.chainFuel l.s.reg (l.d Y)

/-- Requires the grade to have regular cuts and finite energy at *some*
positive definite slot-fee. -/
structure Valid : Prop where
  sheet : l.s.Valid
  pos : 0 < len C X
  regular : ∀ k, l.s.reg (l.F.cut k)
  finite : ∃ Y, M.PD Y ∧ l.width Y ≠ ∞

abbrev Band := Matrix l.s.slot (Fin 2) ℝ

end Sleeve

section
variable {ι : Type}

variable (M)

/-- Scalar probes, with overall right rotation by q. -/
def castProbe (p : Matrix ι (Fin 2) ℝ) (x : Plane) (q : M.Mat) : M.Probe ι :=
  fun i => p.mulVec x i • q

def slotSq (p : Matrix ι (Fin 2) ℝ) (x : Plane) : M.Sq ι :=
  M.square (castProbe M p x 1)

variable {M}
variable [Fintype ι]

/-- Scalar plane fee on a slope, plus the shift. -/
def fee (p : Matrix ι (Fin 2) ℝ) (shift : Triple) (g : M.Sq ι) (x : Plane) : ℝ :=
  M.eval g (slotSq M p x) + diag shift x

def qReal (p : Matrix ι (Fin 2) ℝ) (shift : Triple) (g : M.Sq ι) (x y : Plane) : ℝ :=
  let f := fee p shift g
  f x * f y - M.a⁻¹ * ((f (x + y) - f x - f y) / 2)^2

end

namespace Sleeve

variable (l : Sleeve S X)

def sectorCost (p : l.Band) (shift : Triple) (x y : Plane) : ℝ :=
  ∑ i, l.plate i * qReal p shift (l.s.mean i) x y

def error (p : l.Band) (x y : Plane) : ℝ :=
  l.sectorCost p 0 x y - ∑ i, l.prob i * qReal p 0 (l.slope i) x y

def Labels (p : l.Band) (g : Fin l.n → Triple) : Prop :=
  ∀ i, l.F.mass i ≠ 0 → ∀ x, diag (g i) x =
    M.eval (l.slope i - l.mean) (slotSq M p x)

end Sleeve

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
