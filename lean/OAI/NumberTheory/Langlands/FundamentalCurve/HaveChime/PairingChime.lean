module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.PennantStage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeHorizontal
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Jet
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsogenyMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC

/-! # Guarded renewal

Moving towards tuned loops in unary alignment. Chime renews a sequence
of isogenies with slopes concentrating on both ends, returning to
the same Lie phase. Produces a pair of pennants with prescribed shift,
along with an isogeny on slot evaluations squeezed by chosen constant
comparators, provided the (padded) slot-grade jets are squeezed on the
input sequence (via the displacement theory).
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith ED Filter

class HaveChime : Prop where
  renew {R : Arith} [R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G]
    {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {l : t.Label G} {m : PrimeMotion P G}
    (h : l.RunSetup m) {s : Scalar R} (hs : s.Valid)
    (ec : ∃ Λ, R.EC Λ)
    (u : ℕ → m.H.Isogeny)
    {a b : ℝ}
    (ha : Peaks atTop (fun i => (m.horiz false).realize.bundle (u i).src) (fun _ => a))
    (hb : Peaks atTop (fun i => (m.horiz false).realize.bundle (u i).tgt) (fun _ => b))
    (lo hi : m.H.Isogeny) :
    ∃ X Y : Pennant P L G, X.Valid l m ∧ Y.Valid l m ∧ X.shift = a ∧ Y.shift = b ∧
      let S := m.D.sub.stage false
      ∀ w f, l.SlotOK 0 f →
        (∀ᶠ i in atTop, ∀ W w',
          let v := (S.jet S l m.sample w' 0 f).isogeny ((u i).withRight W)
          lo.Compare v ∧ v.Compare hi) →
        ∃ v : m.H.Isogeny,
          v.src = X.slotH S w f ∧ v.tgt = Y.slotH S w f ∧ lo.Compare v ∧ v.Compare hi
