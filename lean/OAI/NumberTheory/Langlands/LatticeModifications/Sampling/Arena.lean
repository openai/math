module

public import Mathlib.Topology.Algebra.Ring.Real

/-!
# The sampling property

Abstract interface for the **conclusion** of Paper 4, Theorem 13.2.1. Real, stopped,
two-depth version (as needed e.g. in esc:deep). Large depth growth follows readily
from this conclusion and ray concavity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Set Filter
open scoped Topology

/-- Data determining the sampling problem. `X` is the space of (marked) classical points.
`ball` is a single-depth test (`Center` is typically `X` with the native balls); `stable`
will entail that the ball only sees one (selected) reduction. `goodDepth` can be used to
require the secant depths to belong to the value group. Sampling tests *all* admissible
potentials (real bounded, stopped at the second argument of `admissible`). This is for a
fixed geometry and fixed precision of localization; it can also impose other parameters
such as clearance below the stop.

`Root` is typically a **finite** set of templates (marked representatives of cut roots),
`mass` the per-template budget (root multiplicity divided by the cut factor). Each trial
for a root transports along its occurrences (across plaques, translates, etc.). Thus
`Trial` can encode any needed limitation to transported lists.

A covering family specifies which occurrences need be tested: detection must work **for
any** covering family. E.g. on each plaque, choose a single representative among
equivalent descriptions of the same marked root. This avoids paying several times for
the same root if the trials have smaller stabilizers than the root. The existence of
suitable covers is for the applications; one can always require the family of all
occurrences to be a cover. -/
structure Arena where
  X : Type
  Center : Type
  ball : Center → ℝ → Set X
  stable : Center → ℝ → Prop
  goodDepth : ℝ → Prop
  admissible : (X → ℝ) → ℝ → Prop
  dim : ℕ
  Root : Type
  Occ : Root → Type
  Trial : Root → Type
  center : ∀ {r}, Occ r → Trial r → Center
  mass : Root → ℝ
  Covers : (∀ r, Set (Occ r)) → Prop

namespace Arena

variable (A : Arena)

/-- Infimum in a centered ball. Used for nonempty balls and potentials bounded below. -/
def H (u : A.X → ℝ) (x : A.Center) (s : ℝ) : ℝ :=
  sInf (u '' A.ball x s)

/-- Rank budget, stability and universal detection at secant depths `C < D`, for a list
with slope target `j`, tolerance `ξ` and relative budget slack `ε`. -/
structure Good (ξ ε C D j : ℝ) (ts : ∀ r, List (A.Trial r)) : Prop where
  bound (r) : j ^ A.dim * (ts r).length ≤ (1 + ε) * A.mass r
  stable {r} (o : A.Occ r) (t) : t ∈ ts r → A.stable (A.center o t) C
  detect (u : A.X → ℝ) (b : ℝ) (hu : A.admissible u b)
      (low : ∃ x, u x + ξ < b) (c) (hc : A.Covers c) :
    ∃ r, ∃ o ∈ c r, ∃ t ∈ ts r,
      A.H u (A.center o t) D < (⨅ x, u x) + ξ ∧
      A.H u (A.center o t) D - A.H u (A.center o t) C < j * (D - C)

/-- The secant depths `C < D` are good and there is an in-budget universally detecting
list. -/
def HasSample (ξ ε C D j : ℝ) : Prop :=
  A.goodDepth C ∧ A.goodDepth D ∧ ∃ ts, A.Good ξ ε C D j ts

/-- Conclusion of sampling (Paper 4, sm:sampler), two-depth version. Depths can be taken
arbitrarily large. -/
def Sampleable : Prop :=
  ∀ ξ > 0, ∀ ε > 0, ∀ B > 0, ∃ C D, B < C ∧ C < D ∧
    ∀ᶠ j in 𝓝[>] (0 : ℝ), A.HasSample ξ ε C D j

/-- Parameters may vary as long as `C, D` and then `j` can be fixed before specializing
(e.g. common rescaling, work in scaled units). -/
def EventuallySampleable {ι : Type*} (A : ι → Arena) (l : Filter ι) : Prop :=
  ∀ ξ > 0, ∀ ε > 0, ∀ B > 0, ∃ C D, B < C ∧ C < D ∧
    ∀ᶠ j in 𝓝[>] (0 : ℝ), ∀ᶠ i in l, (A i).HasSample ξ ε C D j

end Arena

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
