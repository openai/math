module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Edges

/-!
# Adaptive interpolation interface

P2 `fc:localu:adapt`: convex order also for prices depending on readings at
earlier vertices. Here the property is stated directly on the slit
experiments. It applies whenever one has continuous readings, representing
the fixed-price laws on a common sample space.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set

/-- Price protocol ambient data. -/
structure Book (D : Type) extends Ensemble where
  /-- Vertex set. -/
  I : Type
  /-- Reading indices. -/
  K : Type
  i : K → I
  j : K → I
  f : K → D → ℝ
  /-- Ordered clusters. -/
  n : ℕ
  cluster : I → Fin n
  /-- Closed price intervals. -/
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  /-- Readings on the sample space. Only relevant for allowed price lists. -/
  read : K → (Fin n → ℝ) → space → ℝ

variable {D : Type}

namespace Book

variable (B : Book D)

def src (k : B.K) := B.cluster (B.i k)

def dst (k : B.K) := B.cluster (B.j k)

def stage (k : B.K) : Fin B.n := max (B.src k) (B.dst k)

/-- Allowed price lists. -/
def zone := Icc B.lo B.hi

/-- Restrict the reading indices to a subarray. -/
structure Sub {J : Type} (e : J ↪ B.I) where
  k : B.K
  i : J
  j : J
  source : e i = B.i k
  target : e j = B.j k

/-- Prices in a given setting. -/
abbrev Prices := Fin B.n → B.space → ℝ

/-- Reading at random prices. -/
def signal (p : B.Prices) (k : B.K) (x : B.space) := B.read k (p · x) x

def Interior (p : B.Prices) : Prop :=
  ∀ i x, p i x ∈ Ioo (B.lo i) (B.hi i)

/-- Signed observables at three settings through the first `m` stages. -/
inductive Obs (l p r : B.Prices) (m : ℕ) :
    (B.space → ℝ) → (B.space → ℝ) → (B.space → ℝ) → Prop
  | price (s : ℝ) (i : Fin B.n) : i.val < m →
    Obs l p r m (s • l i) (s • p i) (s • r i)
  | read (s : ℝ) (k : B.K) : (B.stage k).val < m →
    Obs l p r m (s • B.signal l k) (s • B.signal p k) (s • B.signal r k)

/-- The protocol constraint: at all three settings, an interior price,
given by the same linear combination of earlier prices and readings
plus a deterministic affine term. -/
structure Protocol (t : ℝ) (l p r : B.Prices) : Prop where
  left : B.Interior l
  mid : B.Interior p
  right : B.Interior r
  causal (i : Fin B.n) : ObsCone t (B.Obs l p r i.val) (l i) (p i) (r i)

/-- Adaptive interpolation (for one book). -/
def Comparison : Prop :=
  ∀ (t : ℝ), t ∈ Ioo 0 1 → ∀ (l p r : B.Prices), B.Protocol t l p r →
    MaxConvex B.mean.expect B.mean.expect B.mean.expect t (B.Obs l p r B.n)

variable [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

/-- Admissible readings representing the deterministic-price laws. -/
structure Represents (E : Experiments D) : Prop where
  positive (i : Fin B.n) : 0 < B.lo i
  distinct (k : B.K) : B.i k ≠ B.j k
  test (k : B.K) (z) (hz : z ∈ B.zone) :
    NTest (allowed (z (B.src k)) (z (B.dst k))) (B.f k)
  avoids (k : B.K) (h : B.src k ≠ B.dst k) (z) (hz : z ∈ B.zone)
    (a : D) (ha : a ∈ tsupport (B.f k)) :
    z (B.src k) ≠ scale a * z (B.dst k)
  past (k : B.K) (y z) (hy : y ∈ B.zone) (hz : z ∈ B.zone)
    (h : ∀ i, i ≤ B.stage k → y i = z i) :
    B.read k y = B.read k z
  continuous (k : B.K) : ContinuousOn (Function.uncurry (B.read k)) (B.zone ×ˢ univ)
  calls (z) (hz : z ∈ B.zone) {J : Type} [Finite J] (e : J ↪ B.I) :
    let W := E.atPrice (fun i => z (B.cluster (e i)))
    SameCalls B.mean W.mean
      (fun p : B.Sub e => B.read p.k z) (fun p => W.score p.i p.j (B.f p.k))

end Book

variable [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

/-- Adaptive interpolation property. -/
def Experiments.Adaptive (E : Experiments D) : Prop :=
  ∀ B : Book D, B.Represents E → B.Comparison

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
