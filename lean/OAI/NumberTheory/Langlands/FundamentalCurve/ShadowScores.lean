module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground

/-!
# Data used to discuss generic arrows on wires

We gather here the signature needed by curve and graph constructions.
It is common to wires and their large pool of endomorphisms. In the pool,
ranks, heights and window ranks are normalized by total wire rank.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- Nongeneric point space (subspace topology from the spectrum). -/
structure Arena (G : Ground) where
  Pt : Type
  [top : TopologicalSpace Pt]
  [act : MulAction G.Z Pt]
  /-- Inclusion of compact-place points. -/
  inc : G.Pt → Pt

attribute [instance] Arena.top Arena.act

def Arena.Wandering {G} (A : Arena G) (p : A.Pt) : Prop := p ∉ Set.range A.inc

variable {G : Ground}

/-- Measurements and operations on generic arrows. We only require them
to have their intended meaning where specified. -/
structure Scores (A : Arena G) (M : Type) where
  /-- Rational: graph is a code. -/
  rat : M → Prop
  rank : M → ℝ
  /-- Negative of graph degree; for rational arrows. -/
  height : M → ℝ
  /-- Right translation of rational arrows. -/
  tr : G.Z → M → M
  /-- Depth, for rational arrows. On compact-place points this is uniform
  depth over the point. -/
  depth : A.Pt → M → EReal
  /-- Window rank at a point & duration (negative treated as zero), for
  rational arrows strict there. On wandering points we only use tangent
  rank (constant in the duration); correspondingly depth there will be 0 or
  +∞ (according as tangent specialization is nonzero or zero) on strict
  arrows, -∞ on non-strict. -/
  q : A.Pt → ℝ → M → ℝ
  /-- Tangent specialization of a rational arrow strict at a point, as a
  clear arrow on the same wire(s). -/
  tan : A.Pt → M → M

namespace Scores

variable {A : Arena G} {M : Type}
variable (s : Scores A M)

/-- Clear arrows (integral). -/
structure Clear (f : M) : Prop where
  rat : s.rat f
  ht : s.height f = 0

/-- Rational arrows strict at a point. -/
structure StrictAt (p : A.Pt) (f : M) : Prop where
  rat : s.rat f
  ok : 0 ≤ s.depth p f

/-- Strict rational arrows. -/
structure Strict (f : M) : Prop where
  rat : s.rat f
  ok : ∀ p, 0 ≤ s.depth p f

variable {s}

theorem Strict.strictAt {f : M} (h : s.Strict f) (p : A.Pt) : s.StrictAt p f :=
  ⟨h.rat, h.ok p⟩

end Scores
