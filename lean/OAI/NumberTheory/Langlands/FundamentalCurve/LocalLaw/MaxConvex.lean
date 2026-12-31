module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Convex comparison interface

P2 `fc:localu:interpolation` (convex order). We present this as a predicate
on a family (relation) of observable triples at the left, middle, and right
settings. The relation supplies *oriented* readings (e.g., negative sign for
scores used one-sidedly). To use a marked reading with arbitrary coefficients
include it and its negative in the relation. Nonnegative combinations and
deterministic affine quantities, including the parameter coordinate itself,
are automatic.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

variable {X Y Z : Type*}

/-- Nonnegative combinations of observable triples and deterministic affine readings. -/
inductive ObsCone (t : ℝ)
    (obs : (X → ℝ) → (Y → ℝ) → (Z → ℝ) → Prop) :
    (X → ℝ) → (Y → ℝ) → (Z → ℝ) → Prop
  | basic {f g h} : obs f g h → ObsCone t obs f g h
  | aff (a b : ℝ) :
    ObsCone t obs (fun _ => a) (fun _ => (1-t)*a + t*b) (fun _ => b)
  | add {f g h f' g' h'} :
    ObsCone t obs f g h → ObsCone t obs f' g' h' →
      ObsCone t obs (f+f') (g+g') (h+h')
  | smul {c : ℝ} {f g h} :
    0 ≤ c → ObsCone t obs f g h →
      ObsCone t obs (fun x => c * f x) (fun y => c * g y) (fun z => c * h z)

/-- Integrated-max comparison for all finite lists of observables
in the generated cone. First setting `X`, center `Y`, second endpoint `Z`;
`t` is weight on the second endpoint. -/
def MaxConvex (px : (X → ℝ) → ℝ) (py : (Y → ℝ) → ℝ) (pz : (Z → ℝ) → ℝ) (t : ℝ)
    (obs : (X → ℝ) → (Y → ℝ) → (Z → ℝ) → Prop) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] [Nonempty ι]
    (f : ι → X → ℝ) (g : ι → Y → ℝ) (h : ι → Z → ℝ),
    (∀ i, ObsCone t obs (f i) (g i) (h i)) →
    py (Finset.univ.sup' Finset.univ_nonempty g) ≤
      (1-t) * px (Finset.univ.sup' Finset.univ_nonempty f) +
        t * pz (Finset.univ.sup' Finset.univ_nonempty h)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
