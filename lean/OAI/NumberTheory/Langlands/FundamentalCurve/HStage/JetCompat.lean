module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Jet
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Move

/-!
# Compatibility of jets

Transport along based tensor maps, on source and target. On the
source use maps `Over`, on the target `Moves`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S T S' T' : HStage R W)
variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)

/-- Jet compatibility on the source. -/
def JetPre (m : BasedTMap S.F S'.F) (w : ℝ) (a b : Profile G) : Prop :=
  ∃ α : AI (S.jet T l s w a b).c (m.c.seq (S'.jet T l s w a b).c),
    ∀ X, (α.app (S.F.bundle X).obj).hom ≫ₐ
      (S'.jet T l s w a b).c.map (m.ciso X).hom ≫ₐ S'.jetBase T l s w a b X =
      S.jetBase T l s w a b X

/-- Jet compatibility on the target. -/
def JetPost (m : BasedTMap T.F T'.F) (w : ℝ) (a b a' b' : Profile G) : Prop :=
  ∃ α : AI ((S.jet T l s w a b).c.seq m.c) (S.jet T' l s w a' b').c,
    ∀ X, (α.app (S.F.bundle X).obj).hom ≫ₐ S.jetBase T' l s w a' b' X =
      m.c.map (S.jetBase T l s w a b X) ≫ₐ
        (m.tc.mul _ _).inv ≫ₐ
        ((m.ciso X).hom ⊗ₐ T.moveGrade T' l m w a b a' b')

end OAI.NumberTheory.Langlands.FundamentalCurve.HStage
