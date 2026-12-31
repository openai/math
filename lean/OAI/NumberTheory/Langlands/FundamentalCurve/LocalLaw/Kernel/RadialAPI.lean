module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Row
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.LocalLawState

/-!
# Radial spectrum output

We express the decay law with a whole test function, supported on
addresses paying source price. This supports finite and infinite places.
Control for arbitrary kernel times at infinity then uses localization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel

open Set Filter Topology _root_.MeasureTheory

attribute [local irreducible] score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {K : Kernel D G} {E : Experiments D}

/-- Right-side test, with prices positive. Allows ties at finite places. -/
structure Right (p q : ℝ) (f : D → ℝ) : Prop where
  fst : 0 < p
  snd : 0 < q
  test : NTest (allowed p q) f
  side : ∀ a ∈ tsupport f, p ≤ scale a * q

def coeff (K : Kernel D G) (X : UDual G) (p q : ℝ) (f : D → ℝ) : X.Mat :=
  row X (fun x => K.score p q f x 1)

def Active (K : Kernel D G) (X : UDual G) :=
  ∃ p q f, Right p q f ∧ K.coeff X p q f ≠ 0

structure Phase (c : ℝ → G) : Prop where
  continuous : Continuous c
  add : ∀ s t, c (s+t) = c s * c t
  central : ∀ t g, c t * g = g * c t

def twist (K : Kernel D G) (c : ℝ → G) : Kernel D G where
  S p q x y := K.S p q (c (Real.log p) * x) (c (Real.log q) * y)

/-- Decay law for the phase-adjusted kernel. -/
structure Radial (K : Kernel D G) (d : UDual G → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ d X
  decay (X) {p q f} (hf : Right p q f) {u : ℝ} (hu : 0 ≤ u) :
    K.coeff X p (Real.exp u * q) f = Real.exp (-d X * u) • K.coeff X p q f

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel
