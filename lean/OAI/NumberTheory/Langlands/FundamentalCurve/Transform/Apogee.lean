module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.Glass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.TapeMapLabel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Matches.Places

/-!
# The slot transform on form completion

API extending TransformAPI to horizontal models, including form completion
over a non-form-complete ambient. Also compatibility along extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee

open ArithmeticIntersections Arith Extension
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {s : Sample P G} {M : Model s.D} {l : t.Label G} {w : ℝ} {f : Profile G}

/-- Scalars from background wires. -/
def scale (M : Model s.D) (a : Mor (tUnit R.N) (tUnit R.N)) (X : M.R.C) : Mor X X :=
  tScalar (C := M.R.C) (M.F.mapUnit a) X

/-- The stage when we can realize. -/
abbrev stage (s : Sample P G) (c : Bool) : Model s.D :=
  (s.D.sub.horiz c).toArithModel

/-- Comparison of horizontal models. -/
def Over (M N : Model s.D) (e : BasedMap M.F N.F) : Prop :=
  ∀ ⦃X : R.N⦄ (y : s.D.sub.sys.pred X), e.cut (M.cut y) = N.cut y


/-- Construction of slot transforms on horizontal models. -/
structure Facts (l : t.Label G) (s : Sample P G) : Prop where
  valid {c} : (c = true → R.FormComplete) → Valid s.D c (stage s c)
  exists_over {M N c d} : Valid s.D c M → Valid s.D d N → c ≤ d →
    ∃ e, Over M N e
  actual {c w f} : (c = true → R.FormComplete) → l.SlotOK w f →
    Lamp l s (stage s c) w f (phi l s c w f)
  exists_lamp {M c w f} : Valid s.D c M → l.SlotOK w f →
    ∃ i, Lamp l s M w f i
  linear {M c w f i} : Valid s.D c M → l.SlotOK w f →
    Lamp l s M w f i →
    ∀ a X, i.c.map (scale M a X) = scale M a (i.c X)
  over {M N c d e w f i j} : Valid s.D c M → Valid s.D d N →
    Over M N e → l.SlotOK w f → Lamp l s M w f i → Lamp l s N w f j →
    Nonempty (AI (i.c.seq e.c) (e.c.seq j.c))
  right {M c w f i j} (z : TimeGroup G) : Valid s.D c M → l.SlotOK w f →
    Lamp l s M w f i → Lamp l s M w (f.right z) j →
    Nonempty (AI (i.c.seq (translate s.D M z).c) j.c)


/-- The API. -/
class API : Prop extends TransformAPI where
  apogee
    {R : Arith} [Ambient R] {P : PrimePlaces R} {L} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {s : Sample P G} :
    SlotSetup l s → Facts l s
  natural
    {R S : Arith} [Ambient R] [Ambient S] {P : PrimePlaces R} {Q : PrimePlaces S}
    {L} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {s : Sample P G} {s' : Sample Q G}
    {g : Map R S} (hm : g.Matches P Q t.uses)
    (car : hm.strong.wireEmb.Carries s.D s'.D)
    {M N c d w f e i j} :
    SlotSetup l s → SlotSetup (l.map g Q) s' →
    Valid s.D c M → Valid s'.D d N → Lift car M N e →
    l.SlotOK w f → (l.map g Q).SlotOK w f →
    Lamp l s M w f i → Lamp (l.map g Q) s' N w f j →
    Nonempty (AI (i.c.seq e.c) (e.c.seq j.c))

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
