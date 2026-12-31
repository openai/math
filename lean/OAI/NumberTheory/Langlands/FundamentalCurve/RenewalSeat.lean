module

public import OAI.NumberTheory.Langlands.RenewalTwist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.Port
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TwistMover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.AtSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Rel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Post.PostMover

/-!
# Renewed slots with specified bridges

For each slot at external width `w`, the comparison uses the jet at width
`w+c` (where `c` includes any padding). We ask to be able to carry *all*
relations liftable through a twist. Thus there only needs to be one sequence
of slots, regardless of how many extra arrows or spectators we want to carry.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open Filter Topology

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G]

/-- Spectator for preparation. -/
structure Padding (I : Type) (m : PrimeMotion P G) (close : Bool) where
  J : I → (m.horiz close).R.Bundle
  c : I → ℝ

variable {I : Type} {U : UFrame I} {S : Arith}
variable {m : PrimeMotion P G} {close : Bool}

/-- Neutral of rank one after each twist under consideration. -/
structure Padding.Valid (J : Padding I m close) (p : Passage U (fun _ => R) S)
    (v : Place R) : Prop where
  twist : ∃ B : S.Bundle, B.Neutral ∧ B.rank = 1 ∧ Nonempty
    (Bridge p (fun i => (m.twist close v (J.c i)).bundle (J.J i)) B)
  moved {z : I → TimeGroup G} {t} (h : Tendsto z U.f (𝓝 t)) :
    ∃ B : S.Bundle, B.Neutral ∧ B.rank = 1 ∧ Nonempty
      (Bridge p (fun i => (m.moved close v (J.c i) (z i)).bundle (J.J i)) B)

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable [R.NeutralTensor]

/-- Comparison data for all slots. -/
structure RenewSeat
    (p : Passage U (fun _ => R) S) (m : PrimeMotion P G) (close : Bool)
    (l : t.Label G) (l' : t'.Label G)
    (c : I → ℝ) (X : I → (m.horiz close).R.Bundle)
    (A : Pennant Q L G) where
  slot (w : ℝ) {g : Profile G} (hg : l'.SlotOK 0 g) :
    Bridge p (Post.bundles (fun i => m.atSlot close l (w+c i) g) X) (A.slot w g)

namespace RenewSeat

variable {p : Passage U (fun _ => R) S} {m : PrimeMotion P G} {close : Bool}
variable {l : t.Label G} {l' : t'.Label G} {c : I → ℝ}
variable {X Y : I → (m.horiz close).R.Bundle} {A B : Pennant Q L G}
variable (a : RenewSeat p m close l l' c X A) (b : RenewSeat p m close l l' c Y B)

/-- Slot recovery for a given map. -/
def Lifts (r : RelSeq X Y) (f : A.Map B) : Prop :=
  ∀ (w) {g} (hg : l'.SlotOK 0 g),
    (a.slot w hg).Lifts (b.slot w hg)
      (Post.rel (fun i => m.atSlot close l (w+c i) g) r) (f.slot w g)

/-- Carry all liftable arrows. With spectators we in particular
obtain a valid port; slot arrows will therefore lift horizontally. -/
structure Carries (v : Place R) : Prop where
  simple (r : RelSeq X Y)
      (hr : Post.Liftable (fun i => m.twist close v (c i)) U r) :
    ∃ f : A.Map B, f.Valid l' ∧ a.Lifts b r f
  port
      (P Q : I → R.N) (P' Q' : S.N)
      (u : Bridge p (fun i => R.ofN (P i)) (S.ofN P'))
      (u' : Bridge p (fun i => R.ofN (Q i)) (S.ofN Q'))
      (r : Post.WithRel (m.horiz close).F X Y P Q)
      (hr : Post.RotateLiftable (fun i => m.twistMover close v (c i)) U r) :
    ∃ f : A.Port B (S.ofN P') (S.ofN Q'), f.Valid l' ∧
      ∀ (w) {g} (hg : l'.SlotOK 0 g),
        ((a.slot w hg).tensor u).Lifts ((b.slot w hg).tensor u')
          (Post.rotate (fun i => m.slotMover close l (w+c i) g) r) (f.slot w g)

end RenewSeat
end OAI.NumberTheory.Langlands.FundamentalCurve
