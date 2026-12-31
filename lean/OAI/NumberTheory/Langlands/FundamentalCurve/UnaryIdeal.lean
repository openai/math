module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Envelope
public import Mathlib.RingTheory.Ideal.Span

/-!
# Unary ideals

Definition of the chart ideal in Definition fc:topos:unarypattern,
using the equivalent local criterion.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable {G : Ground} {A : Arena G}

open Filter Topology

/-- Local lower bounds with margin on the designated support. -/
def Scores.Pass {L} (s : Scores A L) (a : Pattern G.Pt) (x : L) : Prop :=
  ∀ p ∈ a.carrier, ∃ t, a p < t ∧ ∀ᶠ q in 𝓝 p, t ≤ s.depth (A.inc q) x

namespace Shadow.Stage

variable {k : Type} [Field k] {W : Type} {P : Pool W} {M : Type} {m : M → Model k P}
variable (B : Stage m) (i : M) (s : Scores A (m i).R)

/-- The unary ideal on the chart. We take span so the def doesn't depend
on any law arguments; it doesn't change membership under the laws. -/
def unaryIdeal (a : Pattern G.Pt) : Ideal B.Chart :=
  Ideal.span {x | s.Pass a (B.read i x)}

/-- Bounds achieved by a gate (also strict as a chart element).
Lower bound `F`, inverse pole bound `U`. -/
def Gate (F U : Pattern G.Pt) (x : B.Chart) : Prop :=
  (∀ p, F p ≤ s.depth (A.inc p) (B.read i x)) ∧
  ∃ g : (m i).Rˣ, B.read i x = ↑g ∧
    (∀ p, -↑(U p) ≤ s.depth (A.inc p) ↑(g⁻¹)) ∧
    ∀ p, A.Wandering p → 0 ≤ s.depth p ↑(g⁻¹)

/-- Chart properties sufficient for unary order calculations and loci.
For standard stages one can divide by a gate with a *surplus* (last field).
For the unary stage one has a stronger division property. -/
structure Localizes : Prop where
  strict (x) : s.Strict (B.read i x)
  injective : Function.Injective (B.read i)
  isUnit {x} : (∀ p, IsUnit (s.tan p (B.read i x))) → IsUnit x
  gate {F U : Pattern G.Pt} :
    F.IsCutoff → F.Envelope U → ∃ x, B.Gate i s F U x
  dvd {F U x y} : B.Gate i s F U x → s.Pass U (B.read i y) → x ∣ y
