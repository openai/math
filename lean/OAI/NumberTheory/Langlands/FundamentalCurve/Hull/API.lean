module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Spec
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Budgeted
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Grand
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Signed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Supply

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Spindle Reactor Entangle ED ED.Code MeasureTheory
open scoped Ac

section

variable {Λ d : Type} [Fintype d]
variable {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D]
variable {Y : D}

variable [Division] [TorsionData] [Phases]

/-- Pre environment at one stage. -/
def Seeded (L : Keys d) (t : K0 →+* Mor Y Y)
    (r : Scanner d Y) (b : Charts Y) : Prop :=
  ∃ (Λ : Type) (G : Ac.{0}) (_ : Abel G) (X : Λ → G)
      (f : Assembly X Y) (s : ∀ l, K0 →+* Mor (X l) (X l))
      (rr : ∀ l, Scanner d (X l)),
    Foil s t f ∧
    Budgeted f b ∧
    (∀ l, GeoPre L (s l) (rr l)) ∧
    combine f rr = r

variable {Ω : Type} [MeasurableSpace Ω]

/-- Post environment and dividend law. -/
def Rich (L : Keys d) (Q : Λ → Tilt d)
    (μ : Measure Ω) (label : Ω → Λ) (g : Ω → Mat3) (v : Ω → ℝ)
    (t : K0 →+* Mor Y Y) (r : Scanner d Y) (b : Charts Y) : Prop :=
  ∃ (G : Ac.{0}) (_ : Abel G) (X : Λ → G)
      (f : Assembly X Y) (s : ∀ l, K0 →+* Mor (X l) (X l))
      (rr : ∀ l, Scanner d (X l)) (sale : ∀ l, Sales (X l)),
    Foil s t f ∧
    (∀ l, Booth (s l) (sale l)) ∧
    (∀ c, Dispenses μ label g v (fun l ↦ sale l c) (f c) (b c)) ∧
    (∀ l, GeoPost L (Q l) (s l) (rr l) (sale l)) ∧
    combine f rr = r

/-- Triple of an integral charge matrix. -/
def entries (B : Mat) : Mat3 := ![B 0 0, B 1 1, B 0 1]

end

/-- Reactor supply for a plane of the alignment system. -/
class HullAPI [Division] [TorsionData] [Phases] : Prop where
  supply {Λ d : Type} [Finite Λ] [Fintype d]
      {L : Keys d} (full : Full L) {Q : Λ → Tilt d}
      (symm : ∀ l, (Q l).IsSymm)
      {Ω : Type} [MeasurableSpace Ω]
      {μ : Measure Ω} [IsProbabilityMeasure μ]
      {a β : ℝ} {g T : Ω → Mat3} {v : Ω → ℝ} {label : Ω → Λ}
      (cal : Gram.Calibrated a μ g T)
      (charge : ∀ w, T w = entries (toll L (Q (label w))))
      {I : Type} {U : UFrame I} (ci : U.CI)
      {C D : Ac.{0}}
      [Abel C] [Measured C] [LengthComplete C]
      [Abel D] [Measured D] [LengthComplete D]
      {X : I → C} {Y : D} {k : Grand X Y}
      (shows : k.Shows U β (fun σ ↦ salaryCost μ β σ 1 g))
      {s : ∀ i, K0 →+* Mor (X i) (X i)} {t : K0 →+* Mor Y Y}
      (lands : k.Lands s t)
      {r : ∀ i, Scanner d (X i)} {z : Scanner d Y}
      (pre : ∀ i, Seeded L (s i) (r i) (k.pre i))
      (post : Rich L Q μ label g v t z k.post)
      (matching : Matching Q k.land r z) :
    Supply μ β g T v

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
