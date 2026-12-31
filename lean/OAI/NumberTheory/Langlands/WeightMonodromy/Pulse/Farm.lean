module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Desk
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Gauges
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Hear

/-!
# Finite segment farms

Parameter bundles for constructing segments. Laws (**Farm.Kit**)
of the three main kinds of segments (besides rational high
tails).

The purpose of the cut here: these specifications and the
stable intermediate theory needed to apply them don't depend on
the actual constructions/proofs and all their imports.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField MT Chain
open Real hiding Angle

/-- Data reused for the construction node; goal band J, order
k, temperature H, geometry scales X for templates and U for
projections, log padding u to cover sums over homes. -/
structure Farm (W : Web) (K : GField) where
  S : Desk W K
  J : Band K.G
  k : ℕ
  H : ℝ
  X : ℝ
  U : ℝ
  u : ℝ

namespace Farm

open Analysis.Langlands

variable {W : Web} {K : GField} (P : Farm W K)

abbrev target := P.S.ramp P.J P.k P.H
abbrev Plan (a b : ℕ) (w loss : ℝ) :=
  Segment P.target P.H a b w loss

/-- Conditions at a farm (except segment-dependent). -/
structure Open : Prop where
  ready : P.S.Ready
  source : Source W K
  short : P.J.span ≤ W.L
  pos : 1 ≤ P.k
  large : 1000 ≤ P.X
  temp : Temp P.X W P.H
  gate : 50 ≤ P.U ∧ Square.area⁻¹ ≤ P.U
  count : P.X ^ 5000 ≤ exp P.u

def fuel (m) := feed P.X m P.H
def cost (m) := castFee P.X W K m P.U P.H

def width (m) (w) := castWidth P.U m (w+W.L+1) + P.u

/-- Cast width plus shifts, summation and/or concatenation padding. -/
def span (m : ℕ) (w) := m * W.L + P.width m w + P.u

/-- Parameters for a given chain length and marker band I.
`w` controls width of layer inputs. -/
structure Crew (m : ℕ) (I : Band K.G) (w : ℝ) : Prop where
  pos : 1 ≤ m
  le : (m:ℝ) ≤ P.X
  nonneg : 0 ≤ w
  cap : castWidth P.U m (w+W.L+1) ≤ P.U
  bands (i) : Ladder P.X m (P.S.σ i) P.J I

/-- Conditions to work at the leaves of the recursion: some
marker quote fee f, and room for a single digit. -/
structure Leaf (m : ℕ) (I : Band K.G) (w f : ℝ) : Prop extends P.Crew m I w where
  short : I.span ≤ W.L
  quote : Quote (P.S.box I 1 (P.fuel m)) (w + W.L + 1 + P.u) f
  reps : Reps K W.p 1 w

/-- Loss for the main front row, before cold contribution.
After paying for a marker at f, nearly the mass of J times χ(H). -/
def main (I : Band K.G) (f : ℝ) :=
  P.cost P.k + layerLoss P.X W K P.H + (f + I.mass * chi W.δ (P.fuel P.k))

def pad (m : ℕ) (f : ℝ) :=
  f + P.X⁻¹ ^ 100 * bill W K (boost P.X m P.H) 1 + P.cost m

def cold (j) := Slots.slope P.k P.H j
def ignition (j : ℕ) := P.cold j * exp (j*Template.drift P.X)

/-- Fee of zoom echo (cold scalar + band at H). -/
def dues (j) :=
  bill W K (P.cold j) 1 + P.J.mass * (chi W.δ P.H - chi W.δ (P.cold j))

/-- Contribution of cold row, recovering approximately
the dues less cold scalar and marker costs. -/
def recovery (j) (f : ℝ) :=
  credit P.X W K P.H (P.ignition j) + P.dues j - bill W K P.H 1 - P.pad j f

/-- Front row specification. Main and cold have lengths k and j,
the latter also being the precision target. -/
def Front : Prop :=
  ∀ {w j I I' f f'},
    j < P.k → P.ignition j ≤ P.H →
    P.Leaf P.k I w f → P.Leaf j I' w f' →
    P.Plan j (j+1) (P.span P.k w) (P.main I f - P.recovery j f')

/-- Leaf bulk specification. Covers (k+1)*l digits starting at k,
using layers of width z. -/
def Slab : Prop :=
  ∀ {w I f z} {l : ℕ},
    P.Leaf P.k I w f → Reps K W.p 1 z →
    l * W.L + z + 1 ≤ w →
    P.Plan P.k (P.k + (P.k+1)*l) (P.span P.k w)
      ((P.k+1 : ℝ)*(l * layerLoss P.X W K P.H + P.pad P.k f))

/-- Recursive bulk specification. m is the chain length and
also the child order; l is child precision; tail r covers full
child width; e covers padding. -/
def Cascade : Prop :=
  ∀ {m w I z} {l r e : ℕ} {loss},
    P.Crew m I w → P.k ≤ m*m →
    Segment (P.S.ramp I m (P.fuel m)) (P.fuel m) 0 l (w+P.u) loss →
    Reps K W.p 1 z → Reps K W.p r z →
    l * W.L + z + 1 ≤ w →
    w + P.u + 2 ≤ ((l+r+e : ℕ):ℝ) * W.L →
    P.Plan 0 ((m+1)*l) (P.span m w)
      ((m+1 : ℝ)*(scanCost P.X W K P.H (P.fuel m) l r e loss + P.cost m))

structure Kit : Prop where
  front : P.Front
  slab : P.Slab
  cascade : P.Cascade

def API : Prop :=
  ∀ {W K} [FineWeb W], ∀ P : Farm W K, P.Open → P.Kit

end Farm
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
