module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Pair
public import OAI.NumberTheory.Langlands.RealizationPalette
public import OAI.NumberTheory.Langlands.AR.Defs

/-!
# Resonant pairing between first and second lattices

The degree and all finite-place charges agree up to ratio. Here `post` presents
the specialization of a nonnegative bounded score in a window [0,H] at least
as high as it; `bill` measures the intersection of this specialization with a
cut specialization there (independent of H). This local charge uses standard
local length units (before the place weight).

Single palette; quantify to use multiple levels.
-/

@[expose] public noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands

namespace AR

variable {I : Type} {w : I → ℝ} (R : AR w) (v : I) (X : R.C)

/-- Specialization presented in [0,H]. -/
def post (H : ℝ) (x : Score (Sb (R.gen X))) : Sb (R.win v X 0 H) :=
  ⨆ t ∈ Set.Ioc 0 H, ((R.win v X).ch 0 t 0 H).push (R.sp v (x.ge t) 0 t)

/-- Charge against a cut. -/
def bill (x : Score (Sb (R.gen X))) (u : Sb (R.gen X)) : ℝ :=
  limUnder atTop (fun H => rk (R.post v X H x ⊓ R.sp v u 0 H))

end AR

namespace ArithmeticIntersections

namespace Arith.Specialization

variable {R : Arith} [Coherent R] [Complete R] {v : R.Place}
    (s : Specialization v) (Y : R.Bundle)

/-- Specialization presented in [0,H]. -/
def post (H : ℝ) (x : Score Y.Cut) : Sb (v.reduce 0 H Y.obj) :=
  ⨆ t ∈ Set.Ioc 0 H, (v.slide 0 t 0 H Y.obj).push (s.sp 0 t Y (x.ge t))

/-- Charge against a cut. -/
def bill (x : Score Y.Cut) (u : Y.Cut) : ℝ :=
  limUnder atTop (fun H => rk (s.post Y H x ⊓ s.sp 0 H Y u)) / v.weight

end Arith.Specialization

variable {R : Arith} [Arith.Coherent R] [Arith.Complete R]
    {K : GField} {w : FinPlace K → ℝ}

/-- Preservation up to ratio of (finite) degrees and local charges on paired inputs. -/
structure ScorePair.Resonant (S : AR w) (X : S.C) (A : Palette R K) (Y : R.Bundle)
    (P : ScorePair (Sb (S.gen X)) Y.Cut) : Prop where
  costs : P.Costs (S.d X) Y.d
  bills (v : FinPlace K) : P.Bills (S.bill v X) ((A.spec v).bill Y)

end ArithmeticIntersections
end OAI.NumberTheory.Langlands
