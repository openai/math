module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.RealizeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial

/-!
# Realization preserving endomorphisms

Requested enhancement for the component argument. Used with a finite
group. The commuting family is of size at most the continuum.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
open ArithmeticIntersections Filter Cardinal
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

/-- A test endomorphism of a slot, preserving scalar steps and jets. -/
structure Keeper (t : Tape P L) (I : Box L) (w : ℝ)
    (f : Mor (t.S I w).gen (t.S I w).gen) : Prop where
  step (g) :
    let X := (t.trivialLabel Unit).slotK I w g
    f.push X ≤ X
  leaf (A : R.Bundle) (Y : A.Cut) :
    let s := P.scalarMotion.sample
    let X := Jet.slotJet (t.trivialLabel Unit) s I w A Y
    s.Core A Y → (A.gen ◁ₐ f).push X ≤ X

class KeeperAPI : Prop where
  single (B : Base) [B.Valid] [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] [Finite G]
    {D : B.R.wires.SubRightAct (TimeGroup G)}
    (hd : IsCover B D)
    {L} {t : Tape B.P L} (ht : t.Valid) (hf : t.Full) (hc : t.uses = Set.univ)
    {ι : Type} (size : #ι ≤ 𝔠) {I : ι → Box L} {w : ι → ℝ}
    {f : (i : ι) → Mor (t.S (I i) (w i)).gen (t.S (I i) (w i)).gen}
    (k : ∀ i, Keeper t (I i) (w i) (f i)) :
    ∃ C : B.R.Bundle, C.Neutral ∧ C.rank = 1 ∧
      ∃ (l : (t.amplify C).Label G) (m : PrimeMotion B.P G),
        m.retained ∈ cofinite ∧ l.Phase m ∧ D ≤ m.D ∧
        ∀ i s, (C.gen ◁ₐ f i).push (l.cell (I i) (w i) s) ≤ l.cell (I i) (w i) s

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
