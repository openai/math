module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealBase
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.LocalLawState

/-!
# Cost model at infinity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open _root_.MeasureTheory

variable (D G : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  [Group G] [TopologicalSpace G]

/-- Cost geometry relative to a gauge group. -/
structure RealField where
  n : ℕ
  pos : 0 < n
  cost : G → G → D → ℝ
  continuous : Continuous (fun p : G × G × D => cost p.1 p.2.1 p.2.2)
  upper (x y t) : cost x y t ≤ 1 + Real.exp (-time t / n)
  lower (x y t) : |1 - Real.exp (-time t / n)| ≤ cost x y t
  reversal (x y t) : cost x y t = Real.exp (-time t / n) * cost y x t⁻¹
  triangle (x y z t u) : cost x z (t*u) ≤ cost x y t + Real.exp (-time t / n) * cost y z u
  zero (x) : cost x x 1 = 0
  gauge (a x y) : cost (a*x) (a*y) = cost x y
  recover {I : Type} (x y : I → G) :
    (∀ z, ∀ s : Finset I, ∃ i ∉ s, x i = z) →
    (∀ i j, i ≠ j → cost (y i) (y j) = cost (x i) (x j)) →
    ∃ a : G, ∀ i, cost (y i) (a*x i) 1 = 0
  faithful (a) : (∀ x, cost (a*x) x 1 = 0) → a = 1

namespace RealField

variable {D G} (F : RealField D G)

/-- Raw unit-price density. -/
def tap (x y : G) (u : D) := ((F.cost x y u)^F.n)⁻¹

variable [AtInfinity D]

/-- Address in the unit-price frame. -/
def offset (p q : ℝ) (u : D) := shift D (Real.log q - Real.log p) * u

def density (p q : ℝ) (x y : G) (u : D) :=
  p * F.tap x y (offset p q u)

def kernel : Kernel D G where
  S p q x y := (vol.restrict (allowed p q)).withDensity
    (fun u => ENNReal.ofReal (F.density p q x y u))

end RealField

variable {D} [AtInfinity D]

/-- Output of U7/8, real presentation. -/
def RealState (E : Experiments D) : Prop :=
  ∃ (C : CG) (F : RealField D C.G),
    F.n = localDim D ∧ F.kernel.Presents E ∧ ∀ x, F.kernel.S 1 1 x x = lam.restrict off

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
