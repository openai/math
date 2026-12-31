module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.KeeperAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Post
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Combined specification for simultaneous and keeper realization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

open Cardinal
variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G]

variable {B : Base} [Ambient B.R]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}
variable {L : ℝ} {t : Tape B.P L}

/-- Combined output spec: on a single amplifier, label realizations of
each Lie quotient and (when keeper condition applies) generic labels
at the top respecting endomorphisms. -/
structure Product (D : B.R.wires.SubRightAct (TimeGroup G)) (t : Tape B.P L) where
  C : B.R.Bundle
  neutral : C.Neutral
  rank : C.rank = 1
  full : (t.amplify C).Full
  F : Filter ((t.amplify C).Label G)
  ne : F.NeBot
  big : CardinalInterFilter F (Order.succ 𝔠)
  valid : ∀ᶠ l in F, l.Valid
  realize {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] [IsCompactLie H] (q : G →ₜ* H) :
    Function.Surjective q →
    ∀ {E : B.R.wires.SubRightAct (TimeGroup H)},
    IsCover B E → E.comp (TimeGroup.map q).toMonoidHom ≤ D →
      ∀ᶠ l in F, ∃ m : PrimeMotion B.P H, m.retained ∈ cofinite ∧
        (l.post q).Phase m ∧ E ≤ m.D
  keep (hc : t.uses = Set.univ) {I w f} (k : Keeper t I w f) (s : Set G) :
    ∀ᶠ l in F, (C.gen ◁ₐ f).push (l.cell I w s) ≤ l.cell I w s

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
