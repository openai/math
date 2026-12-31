module

public import OAI.NumberTheory.Langlands.Price.RelationDef
public import OAI.NumberTheory.Langlands.Price.MapBounded
public import OAI.NumberTheory.Langlands.Price.HoloOn.HoloDef
public import OAI.NumberTheory.Langlands.Price.PolyDef
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.Underlying

/-!
# Phase comparison for pairings: statement

Maximum principle as needed from P4 windows:relation.
Here pairings are realized by enhanced functors into a common (possibly
large) stable category. Compatibility with summits is phrased using
Δ bijectivity on mass-null sequences. The endpoint bound is strict
(high aisle tested against low).

`Propagation P Q cond goal` packages disk and half-plane maximum
principles for bounds `goal` on holomorphic families of two prices.
The prices must be complete and a compatibility condition `cond`
must hold, at one point. On the half-plane we allow countably many
boundary exceptions but require a global upper bound.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open DG Metric Filter Topology

structure Propagation {C D : TriCat.{0}} (P : ℂ → Price C) (Q : ℂ → Price D)
    (cond : ℂ → Prop) (goal : ℂ → ℝ → Prop) : Prop where
  disk ⦃c : ℂ⦄ ⦃r d : ℝ⦄ :
    0 < r → HoloOn P (closedBall c r) → HoloOn Q (closedBall c r) →
    (∃ z ∈ closedBall c r, (P z).Complete ∧ (Q z).Complete ∧ cond z) →
    (∀ z ∈ sphere c r, goal z d) →
    ∀ z ∈ closedBall c r, goal z d
  halfPlane ⦃d : ℝ⦄ :
    HoloOn P uhp → HoloOn Q uhp →
    (∃ z ∈ uhp, (P z).Complete ∧ (Q z).Complete ∧ cond z) →
    (∃ b, ∀ z ∈ uhp, goal z b) →
    (∃ s : Set ℝ, s.Countable ∧ ∀ x ∉ s, ∀ b > d, ∀ᶠ z in 𝓝[uhp] (x : ℂ), goal z b) →
    ∀ z ∈ uhp, goal z d

universe u

@[expose] def PairPropagation : Prop :=
  ∀ {C D : DGCat.{0}} {A : DGCat.{u}} [Stable C] [Stable D] [Stable A]
    (P : ℂ → Price C.triCat) (Q : ℂ → Price D.triCat) (F : Enh C A) (G : Enh D A),
    Propagation P Q (fun z => (P z).PairNull (Q z) F.h G.h)
      (fun z => (P z).PairBound (Q z) F.h G.h)

class RelationAPI : Prop where
  pair : PairPropagation.{0}
  big : PairPropagation.{1}
  high {C D : DGCat.{0}} [Stable C] [Stable D]
    (P : ℂ → Price C.triCat) (Q : ℂ → Price D.triCat) (F : Enh C D) :
    Propagation P Q (fun z => (P z).MapBounded (Q z) F.h)
      (fun z => (P z).SendsHigh (Q z) F.h)
  low {C D : DGCat.{0}} [Stable C] [Stable D]
    (P : ℂ → Price C.triCat) (Q : ℂ → Price D.triCat) (F : Enh C D) :
    Propagation P Q (fun z => (P z).MapBounded (Q z) F.h)
      (fun z => (P z).SendsLow (Q z) F.h)

end OAI.NumberTheory.Langlands.Price
