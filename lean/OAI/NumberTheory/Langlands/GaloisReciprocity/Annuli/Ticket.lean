module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pressure
public import OAI.NumberTheory.Langlands.CAT0Defs

/-!
# Local Hodge-price ticket

A ticket consists of pricing strategy (`Market`), the passive points used in it,
and a plate at each root. Pressure is tested on the passive points; grading
leads to the plates, in two steps of common-asymptote motion.
Cf. Paper 8 F8.

The state space here is that of one passive register. Plate coordinates are in
*actual* time, i.e. for normalized units evaluate at coordinates multiplied by σ.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli

/-- Plate squared norm. -/
structure Gram where
  pp : ℝ
  rr : ℝ
  yy : ℝ
  pr : ℝ
  py : ℝ
  ry : ℝ

def Gram.eval (g : Gram) (p r y : ℝ) : ℝ :=
  g.pp*p^2 + g.rr*r^2 + g.yy*y^2 + 2*(g.pr*p*r + g.py*p*y + g.ry*r*y)

/-- Ticket data. I indexes the roots. -/
structure Ticket (K : Type) [NontriviallyNormedField K] (I X : Type) where
  market : Market K
  passive : ℕ → K → X
  gram : Gram
  plate : I → ℝ → ℝ → ℝ → X

variable {K : Type} [NontriviallyNormedField K]
variable {I X : Type}

/-- A step toward a common asymptote. -/
def Toward [Dist X] (a b : I → X) : Prop :=
  ∃ C : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    ∃ e : I → X, (∀ i j, dist (e i) (e j) ≤ C) ∧
      ∀ i, interp (a i) (e i) t = b i

namespace Ticket

variable (t : Ticket K I X) [Zero X]

/-- Top price. -/
def price : ℝ := t.market.price t.market.top

/-- Passive root points together with zero. -/
def start (z : I → K) : Option I → X
  | none => 0
  | some i => t.passive t.market.top (z i)

/-- Graded root points together with zero. -/
def finish (σ : ℝ) : Option I → X
  | none => 0
  | some i => t.plate i 0 0 (t.price * σ)

/--
Validity:

* quoted price, caps (upper bound `C`), metric realization;
* plate on half-space with P-line common to all, positive R-ray giving the
  requested raw state, Y-ray close to P+R within `η`;
* grading contractive certificate.
-/
structure Valid [IsUltrametricDist K] [Fintype I] [Dist X] (p : ℕ)
    (h T : ℝ) (z : I → K) (δ : I → ℝ) (σ : ℝ) (raw : I → ℝ → X) (C η cost : ℝ) :
    Prop extends t.market.Quote p h T z δ t.gram.yy cost where
  norm : ∀ j, j ≤ t.market.top → ∀ x, BLine.pt x ∈ t.market.dom →
    dist (t.passive j x) 0 ^ 2 = σ^2 * t.market.normSq j x
  step : ∀ j, j < t.market.top → ∀ x, BLine.pt x ∈ t.market.dom →
    dist (t.passive j x) (t.passive (j+1) x) ^ 2 = σ^2 * t.market.step j x
  same : ∀ j, j ≤ t.market.top → ∀ x x',
    BLine.pt x ∈ t.market.dom → BLine.pt x' ∈ t.market.dom →
    t.market.same j x x' → t.passive j x = t.passive j x'

  origin : ∀ i, t.plate i 0 0 0 = 0
  common : ∀ i i' p, t.plate i p 0 0 = t.plate i' p 0 0
  metric : ∀ i p r y p' r' y', 0 ≤ y → 0 ≤ y' →
    dist (t.plate i p r y) (t.plate i p' r' y') ^ 2 =
      t.gram.eval (p - p') (r - r') (y - y')
  raw_eq : ∀ i r, 0 ≤ r → t.plate i 0 r 0 = raw i r
  rr : t.gram.rr = 1
  close : t.gram.eval 1 1 (-1) ≤ η^2
  grading : ∃ b : Option I → X, Toward (t.start z) b ∧ Toward b (t.finish σ)

  pp_le : t.gram.pp ≤ C
  yy_le : t.gram.yy ≤ C
  price_le : t.price ≤ C

end Ticket

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli
