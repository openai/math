module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Scale

/-!
# Geometry of vertex pairs

Setup for an arbitrary number of low sides paired with an arbitrary
number of high sides. Think of a complete bipartite graph (many edges
may have weight zero).

* `Route`: data common across all the sides, including width `H`,
  degree `d`, and an upper bound `η` on low cell sizes.
* `P.Link Q U z h v`: the edge from `z` to `h` includes place `v`.
* `portion`: the weight from just that place.
* `weight`: aggregate over places, indexed by low and high vertex.
  In applications, any two contributors to the same edge are
  necessarily at the same prime.
* `LowCut`: each low cell uncut by high boundaries + log-prime.
  Needed throughout.
* `HighCut`: each high cell uncut by low *side* boundaries − log-prime.
  Needed only for high erasure and for the reverse weight formula.
* `Coherent`: relevant for high erasure, when we forget part of the
  low vertex data.

See Thm gn:thm:graph, with a minor **change**
in the weights simplifying prime sums.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real

structure Route (V L : Type*) extends Scale where
  /-- Place weights. -/
  n : V → ℝ
  logP : V → ℝ
  frob : V → Equiv.Perm L
  /-- Which places we use for edges. Often depends just on the prime. -/
  active : Set V

namespace Route

variable {V L ι κ : Type*}

variable (P : Route V L)

structure Good : Prop extends P.toScale.Valid where
  npos (v) : 0 < P.n v
  logP_pos : ∀ v ∈ P.active, 0 < P.logP v

variable (Q : Meshed L ι) (U : Meshed L κ)

/-- One place connects a low vertex with a high vertex. -/
structure Link (z : Q.Vert) (h : U.Vert) (v : V) : Prop where
  active : v ∈ P.active
  label : P.frob v (Q.label z) = U.label h
  inside : Q.seg z ≤ (U.seg h).shift (P.logP v)

/-- Cut all low cells at preimages of high boundaries. -/
def LowCut : Prop :=
  ∀ v ∈ P.active, ∀ j, ∀ s ∈ (U.cell j).endpoints, Q.Clear (s + P.logP v)

/-- Cut high cells to respect preimages of the low side boundaries. -/
def HighCut (Q : Side L) (U : Meshed L κ) : Prop :=
  ∀ v ∈ P.active, ∀ s ∈ Q.I.endpoints, U.Clear (s - P.logP v)

/-- For each high cell and place, all low vertices linked by
that place have the same coarser label (`k`). -/
def Coherent {J : Type*} (k : Q.Vert → J) : Prop :=
  ∀ ⦃z z' h v⦄, P.Link Q U z h v → P.Link Q U z' h v → k z = k z'

/-- Slight share reduction for collision room. -/
def factor (Q U : Side L) : ℝ :=
  exp (-P.η) * (1 - Q.lowOrd P.d / U.highOrd P.H)

/-- Depth of the low reading at a participating place. -/
def depth (Q : Meshed L ι) (U : Side L) (z : Q.Vert) (v : V) : ℝ :=
  P.factor Q.toSide U * U.highOrd P.H * P.logP v *
    exp ((Q.seg z).rep - P.logP v)

/-- Share at a low vertex from a single participating place. -/
def lowShare (Q U : Side L) (v : V) : ℝ :=
  (P.factor Q U / U.horiz) * (P.logP v * exp (-P.logP v)) * P.n v

/-- Share at a high vertex from a single participating place,
assuming also `HighCut`. -/
def highShare (Q U : Side L) (s : ℝ) (v : V) : ℝ :=
  (P.factor Q U / Q.vert) * exp s * P.logP v * P.n v

open Classical in
def portion (z : Q.Vert) (h : U.Vert) (v : V) : ℝ :=
  if P.Link Q U z h v then Q.lowMass P.vol z * P.lowShare Q.toSide U.toSide v else 0

def weight [Fintype V] (z : Q.Vert) (h : U.Vert) : ℝ :=
  ∑ v, P.portion Q U z h v

end Route

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
