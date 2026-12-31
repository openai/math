module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Base
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.MaxConvex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Slit arrays

API isolating the joint laws on a finite list of vertices.
P2: §§U3.3, U4. Uses continuous profiles.
Some of the properties are phrased as identities of one-dimensional
integrated tests; on full supports these also control pointwise
configurations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open MeasureTheory Set
open scoped ENNReal Pointwise

/-- A nonnegative test on `U`. -/
structure NTest {X : Type} [TopologicalSpace X] (U : Set X) (f : X → ℝ)
    : Prop extends TestOn U f where
  nonneg : ∀ x, 0 ≤ f x

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {I : Type}

/-- Allowed addresses for distinct vertices. -/
def allowed (p q : ℝ) : Set D :=
  {a | period D ≠ 0 ∨ p ≠ scale a * q}

/-- All allowed addresses; also restrict to avoid the tie for self edges. -/
def addresses (z : I → ℝ) (i j : I) : Set D :=
  allowed (z i) (z j) ∩ {a | i = j → a ≠ 1}

def checkTest (f : D → ℝ) (a : D) := scale a⁻¹ * f a⁻¹

def liftTest (a b : D) (f : D → ℝ) (u : D) := scale a * f (a * u * b⁻¹)

def slice (t : ℝ) : Set D := {u | time u = t}

def avgTest (p q : ℝ) (f : D → ℝ) :=
  ∫ u, min p (scale u * q) * f u ∂vol

/-- A permitted label (distinct vertices). -/
structure Probe (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    (z : I → ℝ) where
  i : I
  j : I
  f : D → ℝ
  distinct : i ≠ j
  test : NTest (allowed (z i) (z j)) f

/-- A joint law of measurements. -/
structure Edges (D : Type) [MeasurableSpace D] (I : Type) extends Ensemble where
  S : I → I → space → Measure D

def Edges.score (E : Edges D I) (i j : I) (f : D → ℝ) (ω : E.space) :=
  ∫ a, f a ∂(E.S i j ω)

def Edges.read {z : I → ℝ} (E : Edges D I) (p : Probe D z) := E.score p.i p.j p.f

/-- Local finiteness and concentration of a measure on an open set. -/
structure LocalOn (U : Set D) (μ : Measure D) : Prop where
  outside : μ Uᶜ = 0
  fin ⦃K : Set D⦄ : IsCompact K → K ⊆ U → μ K < ∞

/-- Triangle for three positive measures. -/
def MassTriangle (U V W : Set D) (μ ν ρ : Measure D) : Prop :=
  ∀ ⦃K L : Set D⦄, IsCompact K → K ⊆ U → IsCompact L → L ⊆ V → K * L ⊆ W →
    ∀ c : ℝ, (∀ x ∈ K, c ≤ scale x) →
      min (μ K) (ENNReal.ofReal c * ν L) ≤ ρ (K * L)

/-- Conditions on outcomes, common to the ordinary and branched charts. -/
structure Edges.Good (E : Edges D I) (z : I → ℝ) : Prop where
  localOn (i j) (ω) : LocalOn (addresses z i j) (E.S i j ω)
  self (i) (ω) : E.S i i ω = ENNReal.ofReal (z i) • lam.restrict (addresses z i i)
  continuous (p : Probe D z) : Continuous (E.read p)
  check (p : Probe D z) (ω) : E.score p.j p.i (checkTest p.f) ω = E.read p ω
  triangle (i j k) (ω) : MassTriangle (addresses z i j) (addresses z j k) (addresses z i k)
    (E.S i j ω) (E.S j k ω) (E.S i k ω)

/-- Observable triples: signed score times a coefficient, permitted by `P`. -/
inductive Edges.Obs (X Y Z : Edges D I) (P : ℝ → I → I → (D → ℝ) → Prop) :
    (X.space → ℝ) → (Y.space → ℝ) → (Z.space → ℝ) → Prop
  | score (s i j f) : i ≠ j → P s i j f →
    Obs X Y Z P (s • X.score i j f) (s • Y.score i j f) (s • Z.score i j f)

def Edges.Comparison (X Y Z : Edges D I) (t : ℝ) (P : ℝ → I → I → (D → ℝ) → Prop) : Prop :=
  MaxConvex X.mean.expect Y.mean.expect Z.mean.expect t (X.Obs Y Z P)

/-- A family of slit array laws, indexed by vertices and prices.
Only used for positive prices (extend arbitrarily otherwise). -/
structure Experiments (D : Type) [MeasurableSpace D] where
  atPrice {I : Type} [Finite I] (z : I → ℝ) : Edges D I

/-- Equality in law of families of real variables as tested by finite
sums and (put-style) calls. -/
def SameCalls {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (m : Mean X) (n : Mean Y) {K : Type} (f : K → X → ℝ) (g : K → Y → ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] (p : ι → K) (c : ℝ),
    m.expect (fun x => max (c - ∑ i, f (p i) x) 0) =
      n.expect (fun y => max (c - ∑ i, g (p i) y) 0)

def Probe.On {z : I → ℝ} (p : Probe D z) (s : Set I) := p.i ∈ s ∧ p.j ∈ s

/-- Independence for subarrays meeting in at most one vertex, as tested
by the difference of readings. -/
def Edges.Glue (E : Edges D I) (z : I → ℝ) : Prop :=
  ∀ s t : Set I, (s ∩ t).Subsingleton →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (p : ι → Probe D z) (q : κ → Probe D z),
    (∀ i, (p i).On s) → (∀ j, (q j).On t) → ∀ c : ℝ,
    let cost (x y : E.space) :=
      max (c - ((∑ i, E.read (p i) x) - ∑ j, E.read (q j) y)) 0
    E.mean.expect (fun x => cost x x) =
      E.mean.expect (fun x => E.mean.expect (cost x))

/-- Coefficient rule for ordinary price interpolation. -/
def scoreRule (x y z : I → ℝ) (t s : ℝ) (i j : I) (f : D → ℝ) :=
  NTest (allowed (x i) (x j)) f ∧ NTest (allowed (y i) (y j)) f ∧
  NTest (allowed (z i) (z j)) f ∧
  (s ≤ 0 ∨ avgTest (y i) (y j) f =
    (1-t) * avgTest (x i) (x j) f + t * avgTest (z i) (z j) f)

/-- The slit array laws at ordinary prices. -/
structure Experiments.Ordinary (E : Experiments D) : Prop where
  good {I : Type} [Finite I] (z : I → ℝ) (hz : ∀ i, 0 < z i) : (E.atPrice z).Good z
  avg {I : Type} [Finite I] (z : I → ℝ) (hz : ∀ i, 0 < z i) (p : Probe D z) :
    (E.atPrice z).mean.expect ((E.atPrice z).read p) = avgTest (z p.i) (z p.j) p.f
  glue {I : Type} [Finite I] (z : I → ℝ) (hz : ∀ i, 0 < z i) : (E.atPrice z).Glue z
  pad {I J : Type} [Finite I] [Finite J] (x : I → ℝ) (z : J → ℝ)
    (hz : ∀ j, 0 < z j) (e : I ↪ J) (he : ∀ i, z (e i) = x i) :
    SameCalls (E.atPrice x).mean (E.atPrice z).mean
      (fun p : Probe D x => (E.atPrice x).read p)
      (fun p => (E.atPrice z).score (e p.i) (e p.j) p.f)
  transform {I : Type} [Finite I] (x z : I → ℝ) (hx : ∀ i, 0 < x i)
    (c : ℝ) (hc : 0 < c) (a : I → D) (ha : ∀ i, z i * scale (a i) = c * x i) :
    SameCalls (E.atPrice x).mean (E.atPrice z).mean
      (fun p : Probe D x => fun ω => c * (E.atPrice x).read p ω)
      (fun p => (E.atPrice z).score p.i p.j (liftTest (a p.i) (a p.j) p.f))
  comparison {I : Type} [Finite I] (x y z : I → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i)
    (t : ℝ) (ht : t ∈ Ioo 0 1) (h : ∀ i, y i = (1-t) * x i + t * z i) :
    (E.atPrice x).Comparison (E.atPrice y) (E.atPrice z) t (scoreRule x y z t)

/-- Additional comparison with the diagonal at infinity
(`fc:localu:eq11`). Only needed on two vertices. -/
def Experiments.Contact (E : Experiments D) : Prop :=
  ∀ f : D → ℝ, NTest {u | 0 < time u} f →
    ∃ ω, (∫ u, f u ∂lam) ≤ (E.atPrice (fun _ : Fin 2 => 1)).score 0 1 f ω

/-- Deterministic total mass on time slices, with a specified extra amount. -/
def Edges.Totals (E : Edges D I) (z : I → ℝ) (extra : I → I → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ ω, ∀ t ∈ range (time : D → ℝ),
    E.S i j ω (slice t) = ENNReal.ofReal
      (period D * (min (z i) (Real.exp t * z j) + if t = 0 then extra i j else 0))

/-- The exceptional pair. -/
def isPair (x y i j : I) : Prop := (i = x ∧ j = y) ∨ (i = y ∧ j = x)

open Classical in
def branchExtra (x y : I) (r : ℝ) (i j : I) :=
  if isPair x y i j then r - 1 else 0

/-- Branch comparisons, at a tie `z x = z y = 1` at a finite place.
We need two types of comparison: one from 1 to an arbitrarily large
branch value, and one crossing 1 by a small distance. For the second
we assume that prices of any third vertices are low and use time zero only.
All comparisons here are for marked scores (arbitrary sign). -/
structure Experiments.Branch [Finite I] (E : Experiments D) (z : I → ℝ)
    (x y : I) (B : ℝ → Edges D I) : Prop where
  good (r : ℝ) (hr : 1 < r) : (B r).Good z
  totals (r : ℝ) (hr : 1 < r) : (B r).Totals z (branchExtra x y r)
  probe (r : ℝ) (hr : 1 < r) (p : Probe D z) (hp : ¬isPair x y p.i p.j) (c : ℝ) :
    (B r).mean.expect (fun ω => max (c - (B r).read p ω) 0) =
      (E.atPrice z).mean.expect (fun ω => max (c - (E.atPrice z).read p ω) 0)
  along (r R : ℝ) (hr : 1 < r) (hR : r < R) :
    (E.atPrice z).Comparison (B r) (B R) ((r-1)/(R-1)) (fun _ _ _ => NTest univ)
  across (ε : ℝ) (hε : ε ∈ Ioo 0 1) (h : ∀ i, i ≠ x → i ≠ y → z i < 1 - ε)
    (w : I → ℝ) (hx : w x = 1 - ε) (hw : ∀ i, i ≠ x → w i = z i) :
    (E.atPrice w).Comparison (E.atPrice z) (B (1+ε)) (1/2) (fun _ _ _ => NTest (slice 0))

/-- Additional finite-place properties (`fc:localu:U3.3` and `fc:localu:U5`). -/
structure Experiments.Branched (E : Experiments D) : Prop where
  totals {I : Type} [Finite I] (z : I → ℝ) (hz : ∀ i, 0 < z i) :
    (E.atPrice z).Totals z (fun _ _ => 0)
  branches {I : Type} [Finite I] (z : I → ℝ) (hz : ∀ i, 0 < z i)
    (x y : I) (hxy : x ≠ y) (hx : z x = 1) (hy : z y = 1) :
    ∃ B, E.Branch z x y B

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
