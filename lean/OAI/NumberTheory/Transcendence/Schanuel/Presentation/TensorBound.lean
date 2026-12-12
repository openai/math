module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Small
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Operations

/-!
# Interchange inequalities (finite version)
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Extensive PP output volume. -/
abbrev net (b : VolumeData) (p : PP X) : ℝ :=
  p.gen.total b - p.cond.total b

/-- Interchange defect on a pair of PP presentations. -/
def defect (b : VolumeData) (p : PP X) (q : PP Y) : ℝ :=
  net b (p.prod q) - Fintype.card Y * net b p - Fintype.card X * net b q

/-- Extensive estimates on all pairs. -/
structure Bounds (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  lower (b : VolumeData) {X Y : Type} [Fintype X] [Fintype Y] (p : PP X) (q : PP Y) :
    -defect b p q ≤ C * (b.t + p.portLayout.rad + q.portLayout.rad) * p.size * q.size
  upper (b : VolumeData) {X Y : Type} [Fintype X] [Fintype Y] (p : PP X) (q : PP Y)
      {s t d e : ℝ} (hp : p.gen.Small s d) (hq : q.gen.Small t e) :
    defect b p q ≤ C * (b.t + p.portLayout.rad + q.portLayout.rad + s + t) * d * e

end TensorBound
open TensorBound

/-- Finite interchange principle. The defect is nonnegative up to a
controlled error. And nonpositive too for small presentations, up to
an error controlled by their smallness certificates.

The exactness assertion is elementary (one factor has no equations).
Cf. MH §B5: there it is precisely the coherence version in the limit
that makes tensoring by PP useful. We can descend from this finite
Quantitative version. -/
class HasInterchange : Prop where
  bounds : ∃ C : ℝ, Bounds C
  exact_left (b : VolumeData) {X Y : Type} [Fintype X] [Fintype Y] (g : Gen X) (q : PP Y) :
    defect b g.pp q = 0
  exact_right (b : VolumeData) {X Y : Type} [Fintype X] [Fintype Y] (p : PP X) (g : Gen Y) :
    defect b p g.pp = 0
