module

public import OAI.NumberTheory.Langlands.ED.Gauge
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Priced
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph

/-!
# Mixed stall

A gauged family on one axis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve Trop ED

variable [Division] {k : Type} [Field k] {S : Type} [CommRing S] [Algebra k S]
  {ι : Type} [Fintype ι] {R : Arith} {X : R.Bundle}

structure Stall (k : Type) [Field k] (S : Type) [CommRing S] [Algebra k S]
    (ι : Type) [Fintype ι] (X : R.Bundle) where
  basis : k →+* R.k
  ρ : S →ₐ[k] R.End basis X.gen
  A : Diagram ι R.B
  g : Gauge A X

namespace Stall

variable (s : Stall k S ι X)

def act (b : S) := KEnd.hom (s.ρ b)

/-- Pull a coefficient to mixed bundles. -/
def pull (W V : Width ι) (b : S) : Mor (s.A W).gen (s.A V).gen :=
  (s.g.e W).hom ≫ₐ s.act b ≫ₐ (s.g.e V).inv

def cost (W V : Width ι) (b : S) : ℝ :=
  (Bundle.form (s.A W) |>.pole (Bundle.form (s.A V)) (s.pull W V b)).toReal

structure Takes {M : Type} [Ring M] [Algebra k M]
    (m : Meter k M) (f : S →ₐ[k] M) : Prop where
  priced : m.Priced
  rat b : m.rat (f b)
  height b : m.height (f b) = (X.meter s.basis).height (s.ρ b)

variable [Algebra K0 k]

structure Works (p : Framed k ι S) : Prop where
  rank : X.rank = 1
  many : ManyUnits k S
  fam : ∃ a : Scalar R, a.Valid ∧ a.Horizontal s.A
  based : s.g.Based
  acts (b : S) : X.Rat X (s.act b)
  reads : s.g.Reads p s.act

end Stall

def Sweeps {R' : Arith} {X' : R'.Bundle}
    (s : Stall k S ι X) (t : Stall k S ι X')
    (w : ℝ) (i : Width ι → ℝ) : Prop :=
  ∀ U V (u : Sˣ), i U - i V ≤ w * (s.cost U V u + t.cost U V u)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
