module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Simultaneous
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI

/-!
# Simultaneous marking: amplification, pullback and slot epimorphism
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

open ArithmeticIntersections Arith Tower

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : ℝ} {t : Tape B.P L}

/-- Slot lemma for a whole slot on *any* tape; and for any regular
profile inside a box on a simultaneously marked tape. -/
structure SlotTheoremAxes : Prop where
  whole {B : Base} [B.Valid] {L : ℝ} {t : Tape B.P L}
      (ht : t.Valid) (hf : t.Full)
      (b : Box L) {w} (hw : b.mass < w) : (t.ev b w).Epic
  regular {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : ℝ} {t : Tape B.P L}
      {l : t.Label T.K} (hl : T.Simultaneous l)
      (q : LieQuotient T.K) (b : Box L)
      {f} (hf : (l.post q.proj).Regular f) (hb : f ≤ b.profile)
      {w} (hw : f.mass < w) :
      (t.S b w).Rational ((l.post q.proj).slotK b w f) ∧
        (t.ev b w).range ⊔
        (t.S b w).sat ((l.post q.proj).slotK b w f) = ⊤

/-- Any preexisting phases remain phases on amplification. -/
def KeepsAllPhases (t : Tape B.P L) (A : B.R.Bundle) : Prop :=
  ∀ {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]
    {l : t.Label G} {d : PrimeMotion B.P G}, l.Phase d → (l.amplify A).Phase d

structure SimultaneousScope : Prop extends SlotTheoremAxes where
  simultaneous {B : Base} [B.Valid] (T : Tower B) [T.Valid] {L : ℝ}
    (t : Tape B.P L) (ht : t.Valid) (hf : t.Full) (hu : t.uses = Set.univ) :
    ∃ C : B.R.Bundle, C.Neutral ∧ C.rank = 1 ∧ (t.amplify C).mult = t.mult ∧
      KeepsAllPhases t C ∧ ∃ l : (t.amplify C).Label T.K, T.Simultaneous l
  pullback {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : ℝ} {t : Tape B.P L}
    {p q : T.Level} (h : p ≤ q)
    {l : t.Label q.K} (hl : q.IsTape l)
    {w} (hw : 0 ≤ w)
    {A : B.R.Bundle} {X : A.Cut} (hx : p.sample.Core A X) :
    (l.post (Level.projOfLE h)).source.sections p.sample w A X = l.source.sections q.sample w A X
  pullback_simultaneous {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : ℝ} {t : Tape B.P L}
    {l : t.Label T.K} (hl : T.Simultaneous l) {p : T.Level}
    {w} (hw : 0 ≤ w)
    {A : B.R.Bundle} {X : A.Cut} (hx : p.sample.Core A X) :
    (l.post p.proj).source.sections p.sample w A X = l.source.sections T.sample w A X

end OAI.NumberTheory.Langlands.FundamentalCurve
