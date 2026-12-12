module

public import OAI.NumberTheory.Transcendence.Deep.Integral.Period
public import OAI.NumberTheory.Transcendence.Deep.RootSeq
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT

/-!
# Primitive comparison with period coefficients: statement

Consider pairs over an algebraically closed field and a valuation
subring thereof, with separated finite type generic side and proper
integral side. In this situation, for the purpose of giving an
integral period tensor, it suffices to record its valuation-site
cohomological realizations at each finite precision. See `period`,
`Primitive`.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.PM

attribute [local irreducible] tray TraySh.U TraySh.U.map TraySh.U.base
attribute [local irreducible] CxSh.Arrow.rg CxSh.sectionCx CxSh.god

universe u v

variable {K : Type} [Field K] {V : ValuationSubring K}
variable {J : Type u} [Category.{v} J] {G : J ⥤ PairScheme}
variable {u : ValBase G V} {W : Cell J}

/-- Geometry for integral primitive comparison: for each joint of our
cell, a nice pair over the pair of K and V, with the structure map
on the integral side agreeing with the specified base. -/
def Good (u : ValBase G V) (W : Cell J) : Prop :=
  ∀ x, ∃ f : G.obj (W.X x) ⟶ valBase V,
    IsSFT f.left ∧ IsProper f.right ∧ f.right = u.π (W.X x)

/-- Primitive assertions at one index, cell, prime, cut. -/
structure Correct
    (p : ℕ) [Fact p.Prime] (s : Cut) [Admissible p G]
    {R : Type} [CommRing R] [FontaineBase p R]
    (u : ValBase G R) (W : Cell J) (i : ℤ) : Prop where
  bijective_étRaw (n : ℕ) : Function.Bijective (étRaw p s n u W i)
  bijective_ét (n : ℕ) : Function.Bijective (ét p s n u W i)
  kernel (n : ℕ) (x : Periods p s G R W i) : period p s n u W i x = 0 ↔ ∃ y, p^n • y = x
  unique {x y} (h : ∀ n, period p s n u W i x = period p s n u W i y) : x = y
  realize (y : ∀ n, (vPlus p s n G).hcell W i)
    (h : ∀ {m n} (hm : m ≤ n),
      (lowerPlus p G (le_refl s) hm).hcell W i (y n) = y m) :
    ∃ x, ∀ n, period p s n u W i x = y n

/-- Integral primitive comparison with period coefficients. -/
class Primitive : Prop where
  correct
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {V : ValuationSubring K}
    (p : ℕ) [Fact p.Prime] (s : Cut)
    {J : Type u} [Category.{v} J] {G : J ⥤ PairScheme} [Admissible p G]
    {u : ValBase G V} {W : Cell J} (h : Good u W) (i : ℤ) :
    Correct p s u W i

end OAI.NumberTheory.Transcendence.Deep.PM
