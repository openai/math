module

public import Mathlib.Data.Matrix.Mul

/-!
# Group-algebra frames, raw syntax

*Arithmetic estimates*, H.4(a) and K.3.1.

The raw data `Parts` works over a set of functions or their formal
expressions. It permits rectangular frames; for square frames use
a singleton index type `I`, so that `F` and `F'` are ordinary
group-algebra-valued functions.

Orientation: a deck transformation g acts on the left both on
points and on the coordinate vectors (a permutation representation)
read at the lifts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

/-- Data of F and F'. The marked index specifies the identity
summand for a trivial representation (trivial augmentation). -/
structure Parts (G k : Type) where
  I : Type
  [finite : Fintype I]
  [dec : DecidableEq I]
  mark : I
  F : I → G → k
  F' : I → G → k

attribute [instance] Parts.finite Parts.dec

namespace Parts

variable {G k : Type} (f : Parts G k)

def map {K : Type} (ev : k → K) : Parts G K where
  I := f.I
  mark := f.mark
  F i g := ev (f.F i g)
  F' i g := ev (f.F' i g)

variable [Fintype G] {K : Type} [Semiring K]
variable {U : Type} [DecidableEq U]

/-- Apply a permutation representation (passed as function) to F.
Evaluation `ev` specifies where to evaluate the regular functions. -/
def row (ρ : G → Equiv.Perm U) (ev : k → K) : Matrix U (f.I × U) K :=
  .of fun u iv => ∑ g, if ρ g iv.2 = u then ev (f.F iv.1 g) else 0

/-- Apply a permutation representation to F'. -/
def col (ρ : G → Equiv.Perm U) (ev : k → K) : Matrix (f.I × U) U K :=
  .of fun iu v => ∑ g, if ρ g v = iu.2 then ev (f.F' iu.1 g) else 0

variable [Group G]

open Classical in
/-- FF' = 1 with trivial augmentation at a fiber. -/
structure Sound (ev : k → K) : Prop where
  prod (h : G) :
    ∑ i, ∑ g, ev (f.F i g) * ev (f.F' i (g⁻¹ * h)) = if h = 1 then 1 else 0
  aug (i : f.I) : ∑ g, ev (f.F i g) = if i = f.mark then 1 else 0
  aug' (i : f.I) : ∑ g, ev (f.F' i g) = if i = f.mark then 1 else 0

/-- Equivariance from `here` to `there` (the evaluations at ξ resp. gξ). -/
structure Deck (g : G) (here there : k → K) : Prop where
  row (i : f.I) (h : G) : there (f.F i h) = here (f.F i (g⁻¹ * h))
  col (i : f.I) (h : G) : there (f.F' i h) = here (f.F' i (h * g))

end Parts

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
