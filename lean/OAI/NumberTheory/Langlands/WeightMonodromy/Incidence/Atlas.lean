module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Overlap
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Square
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Mixer

/-!
# Incidence atlas

Abstract interface for incidence in a common lattice, as produced
by the unified Frobenius incidence engine.

* `Atlas`: the charts (families of subobjects) for every meshed side
  at once; and assigned edges.
* `IncidenceLaw`: quantitative square and erasure properties.
  `Reg` selects the "regular" label sets (in arithmetic applications,
  pulled from a small Galois group).

Use `Square` directly if all that matters is a given pair.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

variable {S : Type*} {V L : Type}

/-- Atlas on the label set `L`, in the lattice `S`. -/
structure Atlas (L : Type) (S : Type*) where
  low {ι : Type} (Q : Meshed L ι) : Q.Vert → S
  high {ι : Type} (Q : Meshed L ι) : Q.Vert → S
  edge {ι κ : Type} (Q : Meshed L ι) (U : Meshed L κ) : Q.Vert → U.Vert → S

/-- Slope-label region of a side; used for keeping track of disjointness
in mixed erasure. -/
def Side.region (Q : Side L) : Set (ℝ × L) :=
  Q.I.set ×ˢ Q.S

namespace Scale

/-- Low side, fine meshing. -/
structure LowChart (s : Scale) {ι : Type} (Q : Meshed L ι) : Prop where
  low : s.Low Q.toSide
  quality : Q.Quality s.R s.η

/-- High side, fine meshing. -/
structure HighChart (s : Scale) {ι : Type} (U : Meshed L ι) : Prop where
  high : s.High U.toSide
  quality : U.Quality s.R s.η

end Scale

variable [Lattice S] [BoundedOrder S] [Fintype V]

namespace Atlas

variable (a : Atlas L S) (P : Route V L)
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Coarse square: a square with some choice of edges compatible
with the exact overlap weights. -/
def CoarseSquare (r : S → ℝ) (Q : Meshed L ι) (U : Meshed L κ) (ε : ℝ) : Prop :=
  ∃ E, Square r (a.low Q) (Q.lowMass P.vol) (a.high U) (U.highMass P.vol)
    E (P.overlapWeight Q U) ε

end Atlas

/-- Incidence and erasure law (error `P.ε` relative to volume).

* For fine meshes, assume `LowCut` to connect the partners.
* In higher erasure, we need both cuts, stronger fit, and coherence:
  group low vertices so each high vertex, at a given place, can only
  be connected to vertices in one group. The resulting (aggregated)
  edges can then be selected arbitrarily. For instance, simply grouping
  by low label will do.
-/
structure IncidenceLaw (P : Route V L) (r : S → ℝ)
    (a : Atlas L S) (Reg : Finset L → Prop) : Prop where
  square {ι κ : Type} [Fintype ι] [Fintype κ]
      {Q : Meshed L ι} {U : Meshed L κ} :
    P.LowChart Q → P.HighChart U → Reg U.S → P.LowCut Q U →
      Square r (a.low Q) (Q.lowMass P.vol) (a.high U) (U.highMass P.vol)
        (a.edge Q U) (P.weight Q U) (P.ε * P.vol)
  mixer_low {ι : Type} [Fintype ι] {Q : Meshed L ι} :
    P.LowChart Q →
      ∃ M : Mixer (ℝ × L) r (Q.lowMass P.vol) (P.ε * P.vol),
        ∀ {κ : Type} [Fintype κ] {U : Meshed L κ},
          P.HighChart U → P.LowCut Q U →
            M.Compatible U.region (a.edge Q U) (P.weight Q U)
  mixer_high {κ : Type} [Fintype κ] {U : Meshed L κ} :
    P.HighChart U → Reg U.S →
      ∃ M : Mixer (ℝ × L) r (U.highMass P.vol) (P.ε * P.vol),
        ∀ {ι : Type} [Fintype ι] {Q : Meshed L ι},
          P.LowChart Q → P.LowCut Q U → P.HighCut Q.toSide U →
          P.Strong Q.toSide U.toSide →
          ∀ {J : Type} (k : Q.Vert → J), P.Coherent Q U k →
            M.Compatible Q.region
              (fun h => groupSup k (fun z => a.edge Q U z h))
              (fun h => groupSum k (fun z => P.weight Q U z h))
  coarse {ι κ : Type} [Fintype ι] [Fintype κ]
      {Q : Meshed L ι} {U : Meshed L κ} :
    P.Low Q.toSide → P.High U.toSide → Reg U.S →
      Q.Quality P.R (1 / 16) → U.Quality P.R (1 / 16) →
      a.CoarseSquare P r Q U (P.ε * P.vol)

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
