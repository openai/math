module

public import OAI.NumberTheory.Langlands.BLine.Harm
public import OAI.ArithmeticGeometry.Langlands.Depth

/-!
# Local pressure test interface

Paper 8 F8. Single color ordinary case. Abstract pressure on active ramp families,
as used in the price estimate. Used in the P8
comparison via Paper 9.

`Market` is fixed in advance (using period transport); `Pressure` describes an
arbitrary test against it. Consumers construct pressure from the P1 tapes.

Normalization: `p`-valuation depths, *not* depths multiplied by log(p). Heights and
rates divided by vertical unit `σ` and `σ/a` respectively, where `a > 0` is the age
unit. Area normalized accordingly (vertical unit times slab rank per age unit).
See eventual assembly.

`h` is a small positive number serving both as tolerance and as cap parameter.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli

open ArithmeticGeometry.Langlands

/-- Rates requested at precision `h`. -/
def rates (h : ℝ) : Set ℝ := Set.Icc h h⁻¹

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Numeric side of prices and passive inputs: displacement norms, consecutive squared
displacements (`step j` is between prices `j`, `j+1`), and equality test. -/
structure Market (K : Type) [NontriviallyNormedField K] where
  dom : Set (BLine K)
  top : ℕ
  price : ℕ → ℝ
  normSq : ℕ → K → ℝ
  step : ℕ → K → ℝ
  same : ℕ → K → K → Prop

namespace Market

variable (m : Market K)

/-- Active inputs: position and ramp rate. -/
def allows (h : ℝ) : Set (K × ℝ) :=
  {i | BLine.pt i.1 ∈ m.dom ∧ i.2 ∈ rates h}

/-- Consecutive price difference. -/
def delta (j : ℕ) : ℝ := m.price (j+1) - m.price j

/-- Caps and admissibility provided with a market. -/
structure Fits (h : ℝ) : Prop where
  open_dom : IsOpen m.dom
  price_allowed : ∀ j, j ≤ m.top → m.price j ∈ rates h
  norm_le : ∀ j, j ≤ m.top → ∀ z, BLine.pt z ∈ m.dom → m.normSq j z ≤ h⁻¹

end Market

/-- Finite list of centers for expressing a harmonic contact potential. -/
structure Poles (K : Type) where
  count : ℕ
  pos : 0 < count
  center : Fin count → K

omit [IsUltrametricDist K] in
/-- Mean depth away from the centers (Paper 8 F3.2, with v(p)=1). -/
def Poles.potential (q : Poles K) (p : ℕ) (z : K) : ℝ :=
  (∑ i, -(Real.log (dist z (q.center i)) / Real.log p)) / q.count

omit [NontriviallyNormedField K] [IsUltrametricDist K] in
/-- Family of active ramp inputs as a finite set. -/
def orders {I : Type} (s : Finset I) (z : I → K) (r : I → ℝ) : Finset (K × ℝ) :=
  s.image fun i ↦ (z i, r i)

/--
Pressure test: `F` describes pressure at each price level, with height bias `price * a`,
where `a` (here only) denotes the shift center in normalized units.
-/
structure Pressure (p : ℕ) (m : Market K) (h a : ℝ) (F : ℕ → Finset (K × ℝ) → ℝ) :
    Prop where
  empty : ∀ j, j ≤ m.top → F j ∅ = 0

  -- Ambient finite sets; `allows` is only required for the orders actually used.
  single : ∀ j, j ≤ m.top → ∀ (S : Finset (K × ℝ)), ↑S ⊆ m.allows h →
    ∀ z r, (z,r) ∈ m.allows h →
      F j (insert (z,r) S) - F j S ≤
        ((m.price j * a)^2 + m.normSq j z) / (2*r) + h

  discount : ∀ j, j < m.top →
    ∀ {I : Type} (s : Finset I) (z : I → K) (r r' : I → ℝ),
      (∀ i ∈ s, (z i, r i) ∈ m.allows h) →
      (∀ i ∈ s, (z i, r' i) ∈ m.allows h) →
      (∀ i ∈ s, h ≤ r i - r' i) →
      F (j+1) (orders s z r) - F j (orders s z r') ≤
        ∑ i ∈ s, (((m.delta j * a)^2 + m.step j (z i)) / (2*(r i - r' i)) + h)

  merge : ∀ j, j ≤ m.top → ∀ w, BLine.pt w ∈ m.dom →
    ∃ q : Poles K, (∀ i, Deep p (w - q.center i) 1) ∧
      ∀ z, BLine.pt z ∈ m.dom → (∀ i, z ≠ q.center i) → m.same j z w →
      ∀ r : ℝ, r ∈ rates h → (∃ d : ℚ, r = d) → q.potential p z = r →
      ∀ (S : Finset (K × ℝ)), ↑S ⊆ m.allows h → (w,r) ∈ S →
        F j (insert (z,r) S) = F j S

  subharmonic : ∀ j, j ≤ m.top → ∀ x ∈ m.dom,
    ∀ {I : Type} (s : Finset I) (z : I → K → K) (r : I → K → ℝ),
      (∀ i ∈ s, z i = id ∨ ∃ w, BLine.pt w ∈ m.dom ∧ z i = fun _ ↦ w) →
      (∀ i ∈ s, BLine.HarmAt x (r i)) →
      (∀ i ∈ s, ∀ᶠ y in x.cn, r i y ∈ rates h) →
      BLine.WPSHAt x (fun y ↦ F j (orders s (fun i ↦ z i y) (fun i ↦ r i y)))

namespace Market

variable {I : Type} [Fintype I] (m : Market K)

/-- Top rate at each root: diagonal term making total equal to top price.
`δ` is the sum of the off-diagonal contacts. -/
def rootRate (δ : I → ℝ) (i : I) : ℝ := m.price m.top - δ i

/--
The guarantee provided with a market: upper bound for pressure at the roots,
using the variance `V` of the graded passive ray at unit time.
-/
structure Quote (p : ℕ) (h T : ℝ) (z : I → K) (δ : I → ℝ) (V cost : ℝ) : Prop
    extends m.Fits h where
  orders_allowed : ∀ i, (z i, m.rootRate δ i) ∈ m.allows h

  upper : ∀ a : ℝ, a ∈ Set.Icc (T/2) (5*T/2) →
    ∀ F, Pressure p m h a F →
      F m.top (orders Finset.univ z (m.rootRate δ)) ≤
        Fintype.card I * (m.price m.top * (a^2 + V) / 2 + cost)

end Market

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli
