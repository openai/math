module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalOverlap

/-!
# Two compact and wandering invoices needed for mill outcomes
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
open Level
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  {L : T.Level} {q : LieQuotient T.K} {m : Mill q} {A C : Profile q.G}
  {X Y : B.R.NG} {i : Mor X m.wire} {p : Mor m.wire Y}

def CompactInvoice (L : T.Level) : Prop :=
  ∀ {q : LieQuotient T.K} {m : Mill q} {A C : Profile q.G}
    {X Y : B.R.NG} {i : Mor X m.wire} {p : Mor m.wire Y},
    m.Provides L A C i p → ∀ (χ : L.CompactPt) (d : ℝ), 0 ≤ d →
    L.wires.cokernelLength χ d (i ≫ₐ p) =
      (B.R.ofNG m.V).rank *
        χ.eval.tapeOverlap (B.compact χ.label).canSpec m.l m.w d A C

def WanderingInvoice (L : T.Level) : Prop :=
  ∀ {q : LieQuotient T.K} {m : Mill q} {A C : Profile q.G}
    {X Y : B.R.NG} {i : Mor X m.wire} {p : Mor m.wire Y},
    m.Provides L A C i p → A.mass + C.mass ≤ m.w →
    Disjoint (Function.support A) (Function.support C) →
    ∀ x, L.arena.Wandering x → L.wires.score.q x 0 (i ≫ₐ p) = L.wires.size Y
