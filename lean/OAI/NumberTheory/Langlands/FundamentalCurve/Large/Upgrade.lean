module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Classifies
public import OAI.NumberTheory.Langlands.FundamentalCurve.RecoveryCoverAPI
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Covering supplement statement

Coefficients M or G can be in Type 1. This is for the
explicit sites of the curves (and their explicit deck quotients). No change
to definitions or size convention on the curve, site, universal group, etc.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Sites _root_.CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}

/-- Strengthened covering statements. -/
structure Consequences (D : Display k) : Prop where
  [site : IsSite D]
  constant {M : Type 1} [TopologicalSpace M] [T2Space M] [CompletelyRegularSpace M]
    (s : (X : D.Test) → C(X.base.space, M))
    (nat : ∀ {X Y : D.Test} (f : X ⟶ Y) x, s Y (locMap f x) = s X x) :
    ∃! m, ∀ X x, s X x = m
  trivial {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MetrizableSpace G] (P : BigTorsor D G) : P.HasSection
  compact {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] (P : BigTorsor D G) : P.HasSection
  quotient {K : Type} [Group K] (S : Deck D K)
    (G : Type 1) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MetrizableSpace G] :
    letI : TopologicalSpace K := ⊥
    Classifies S.canonical G

/-- At full level. In particular apply
`((upgrade T).separated.quotient (T.zfCover ι) G)` to upgrade the
fc:main:cover discrete-universality clause to Type 1 coefficients. -/
structure Upgrade {B : Base} [B.R.NeutralTensor] (T : Tower B)
    [SecondCountableTopology T.K] : Prop where
  stack : Consequences ((Tower.Level.full (T := T)).game.stack (Context.free _ 1))
  unseparated : Consequences (T.commonCurve.stage false (Context.free _ 1))
  separated : Consequences T.commonSite

end OAI.NumberTheory.Langlands.FundamentalCurve.Large
