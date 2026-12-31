module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Edges
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.HaarMean

/-!
# State presentations of the array laws

Common output of U6 and U7/U8. Regard a group element as a state (possibly
redundantly); kernel arguments are always ordered (source, target).
The compact symmetry group changes all states simultaneously ("gauge").
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal Pointwise

structure Kernel (D G : Type) [MeasurableSpace D] where
  S : ℝ → ℝ → G → G → Measure D

namespace Kernel
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (K : Kernel D G)

def score (p q : ℝ) (f : D → ℝ) (x y : G) :=
  ∫ a, f a ∂K.S p q x y

def read {I : Type} {z : I → ℝ} (p : Probe D z) (x : I → G) :=
  K.score (z p.i) (z p.j) p.f (x p.i) (x p.j)

/-- Same state. -/
def Alias (x x' : G) : Prop :=
  ∀ p q : ℝ, 0 < p → 0 < q → ∀ y, K.S p q x y = K.S p q x' y

/-- Recover up to common gauge on "universal" arrays of states
with redundant representatives. -/
def Recovery (P : Set ℝ) : Prop :=
  ∀ {I : Type} (z : I → ℝ) (x y : I → G),
    (∀ i, z i ∈ P) →
    (∀ p ∈ P, ∀ g : G, ∀ s : Finset I, ∃ i ∉ s, z i = p ∧ x i = g) →
    (∀ i j, i ≠ j → K.S (z i) (z j) (x i) (x j) = K.S (z i) (z j) (y i) (y j)) →
    ∃ a, ∀ i, K.Alias (y i) (a * x i)

/-- The law is realized by iid Haar states. -/
structure Presents (E : Experiments D) : Prop where
  loc {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x y) : LocalOn (allowed p q) (K.S p q x y)
  gauge {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a x y) : K.S p q (a * x) (a * y) = K.S p q x y
  scale {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 < c)
    {f : D → ℝ} (hf : NTest (allowed p q) f) (x y) :
    K.score (c*p) (c*q) f x y = c * K.score p q f x y
  continuous {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {f : D → ℝ}
    (hf : NTest (allowed p q) f) (x y) :
    ContinuousAt (fun v : (ℝ × ℝ) × G × G => K.score v.1.1 v.1.2 f v.2.1 v.2.2)
      ((p, q), x, y)
  calls {I : Type} [Finite I] (z : I → ℝ) (hz : ∀ i, 0 < z i) :
    SameCalls (Haar (I → G)) (E.atPrice z).mean (K.read (z := z)) (E.atPrice z).read
  recovery : K.Recovery (Ioi 0)
  faithful (a : G) (h : ∀ x, K.Alias (a * x) x) : a = 1

end Kernel

/-- Bundled compact group. -/
structure CG where
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  [compact : CompactSpace G]
  [t2 : T2Space G]

attribute [instance] CG.group CG.top CG.topGroup CG.compact CG.t2

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G]

/-- Additional covariance at a prime.

For a lift change at both vertices, the score at new prices,
with test lifted, is the old score. -/
structure Kernel.FiniteLift (K : Kernel D G) (q : D →ₜ* G) : Prop where
  onto (x : G) : ∃ l : kerTime D, q l = x
  lift (a b : D) {s t p p' : ℝ} (hp : 0 < p) (hp' : 0 < p')
    (hs : s * scale a = p) (ht : t * scale b = p')
    {f : D → ℝ} (hf : NTest (allowed p p') f) (x y) :
    K.score s t (liftTest a b f) (x * q a) (y * q b) = K.score p p' f x y

/-- Output of U6, finite presentation. -/
def FiniteState (E : Experiments D) : Prop :=
  ∃ (C : CG) (K : Kernel D C.G) (q : D →ₜ* C.G), K.Presents E ∧ K.FiniteLift q

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
