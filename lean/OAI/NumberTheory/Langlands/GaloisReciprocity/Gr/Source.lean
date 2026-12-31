module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Target
public import OAI.NumberTheory.Langlands.RankStair
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Filtration criterion for graded transmission

Here we isolate all the input from chamber-specific constructions. See L7 "Neutral charts from score bins", for the case of an
actual binning which is what we need (passage to this criterion elsewhere).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

open Filter

/-- Tape cost (negative degree), final units. -/
def View.cost {A : Base} (v : View A) (w : ℝ) (x : v.Cut w) : EReal :=
  ↑v.c * (-(v.T w).d x)

variable {I : Type} {A : I → Base}

/-- Choice of grading filtrations with expected fractions. `n` is the number
of layers (we include both outer edges when making comparisons). -/
structure Source (V : ∀ i, View (A i)) where
  n : I → ℕ
  stair (w : ℝ) (i : I) : RankStair (n i) ((V i).Cut w)
  k (i) (j : Fin (n i + 1)) : ℝ

namespace Source

variable {V : ∀ i, View (A i)} (S : Source V) (U : UFrame I)

/-- Respect the filtrations. -/
structure Admits (w u : ℝ) (f : Arrows V w u) : Prop where
  src : 0 ≤ w
  dst : 0 ≤ u
  le : ∀ᶠ i in U.f, ∀ j,
    (((V i).T w).map ((V i).T u) (f i)).push (S.stair w i j) ≤ S.stair u i j

/-- Criterion for successful graded transmission. Each test is only
required with *fixed* final parameters, including the widths. -/
structure Balanced : Prop where
  /-- Single-prime Hop maps respect filtrations. -/
  hop (p) {u w} : 0 ≤ u → u ≤ w →
    S.Admits U w u (fun i => (V i).rad p u w)
  /-- Vanishing total cost. -/
  clear {w} : 0 ≤ w → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f,
    ∑ j, (V i).cost w (S.stair w i j) ≤ ↑ε
  /-- Ambient histogram, summed error tends to zero. -/
  hist {w} : 0 ≤ w → Tendsto (fun i =>
    ∑ j, ((V i).c * rk (S.stair w i j) - S.k i j * w)) U.f (nhds 0)
  /-- Slot histogram lower bound (only required on narrow bands). -/
  box {w} (D : Box 0.54) : D.mass < w → D.band.len < 0.01 → ∀ᶠ i in U.f, ∀ j,
    S.k i j * D.mass ≤ (V i).c * rk ((V i).box w D ⊓ S.stair w i j)

end Source

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
