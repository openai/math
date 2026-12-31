module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Sound
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Illustrated
public import OAI.NumberTheory.Langlands.FundamentalCurve.Refrain
public import OAI.NumberTheory.Langlands.Valid

/-!
# Scope of the point jet results

Paper 2 fc:orb:jet and fc:orb:thin, etc.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.PressMark

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {W : WireClass R}

open WireSys Refrain

/-- One stage with action. -/
structure Seal (W : WireClass R) (l : t.Label G) (s : Sample P G)
    {H : Type} [Group H] [TopologicalSpace H] (D : R.wires.SubRightAct (TimeGroup H))
    (π : TimeGroup G → TimeGroup H) (K : Subgroup (TimeGroup G)) (V : Set (TimeGroup G)) :
    Prop where
  illustrated : W.Illustrated D
  card : Card (W.deck D.sub) l s K
  drop : Drop (W.deck D.sub) (W.deck D.sub) l s
  /-- Section-budget effect at this stage. -/
  bound : let T := W.deck D.sub
    ∀ {w b}, (T.slots l).OK w b → ∀ x : Point T.H, ∀ M [IsTorsion M],
      x ((T.jet T l s w 0 b).c M) ≤ t.mult * T.H.deg M
  /-- Thin reading and integrated bounds. -/
  sound [Finite K] : Sound (W.deck D.sub) l s K V (fun z => illustrated.toSpin.act (π z))

structure Press (W : WireClass R) (l : t.Label G) (s : Sample P G) : Prop where
  seeds : Seeds l s
  /-- Full level, arbitrary regular profiles. All centers. -/
  here : Seal W l s s.D id ⊥ Set.univ
  /-- Fixed stage, invariant profiles; reading uses centers in time×J for finite J. -/
  there (J : Subgroup G) : Seal W l s (fixed J s.D) project (K J) {z | z.2 ∈ J}
  /-- Jet functors *from* the full stage *to* the fixed stage, and compatibility
  between stages. -/
  cross (J : Subgroup G) :
    let S := W.deck s.D.sub
    let T := W.deck (fixed J s.D).sub
    Drop S T l s ∧ Match S T l s

class API : Prop where
  press {B : Base} [B.Valid] [B.R.NeutralTensor] {P : PrimePlaces B.R}
    {L : ℝ} {t : Tape P L} {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    {m : PrimeMotion P G} {l : t.Label G} {W : WireClass B.R} :
    t.Full → l.Phase m → W.HasTape t →
      Press W l m.sample
  front {R : Arith} [Ambient R] {P : PrimePlaces R}
    {L : ℝ} {t : Tape P L} {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    {m : PrimeMotion P G} {l : t.Label G} {W : WireClass R} :
    t.Full → l.Phase m → W.HasTape t →
      Seeds l m.sample ∧ Seal W l m.sample m.sample.D id ⊥ Set.univ

end OAI.NumberTheory.Langlands.FundamentalCurve.PressMark
