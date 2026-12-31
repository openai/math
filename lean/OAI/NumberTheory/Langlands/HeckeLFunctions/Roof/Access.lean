module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Surface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Horizontal

/-!
# Access through a vertical category

The strong realization with transported unary inputs in det:axis (1).
We exhibit actual maps; in particular this gives a convenient route to
det:axis (4) via the composite on the active unary category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve Tower Vertical
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {D : Family T}
  {J : Type} [Finite J] {y : J} {L : T.Level}

/-- Untwisted vertical category notation. -/
abbrev V (D : Family T) (y : J) (L : T.Level) := D.cat y L .bare

/-- Ordinary horizontal arithmetic = unary coherent category,
here always without form completion. -/
abbrev H (L : T.Level) := L.horiz false

/-- Compatibility on wire cuts with one axis's placement. -/
def Entrance (j : J) (f : BasedTMap (H L).F (V D y L).F) : Prop :=
  ∀ ⦃X⦄ (p : L.D.sub.sys.pred X),
    (V D y L).see (f.cut ((H L).cut p)) = T.enter j p.1

variable (e : T.Active y) [e.Valid]

local notation "L'" => L.map e.base e.m

/-- Realization of V in a valid active realization's extension, via its
horizontal unary category. -/
def Exit (g : BasedMap (V D y L).F (e.neutral.seq (H L').F)) : Prop :=
  ∀ ⦃X⦄ (p : ((V D y L).bundle X).Cut),
    (H L').realize.cut (g.cut p) = e.onWire ((V D y L).see p)

/-- Whole-square composite, through horizontal realization. -/
@[implicit_reducible]
def run (f : BasedMap (H L).F (V D y L).F)
    (g : BasedMap (V D y L).F (e.neutral.seq (H L').F)) :
    BasedMap (H L).F (e.neutral.seq e.R.nInclT) :=
  f.seq (g.seq ((H L').realize.restrict e.neutral))

/-- Ambient realization via an exit (realizing the category itself). -/
@[implicit_reducible]
def out (g : BasedMap (V D y L).F (e.neutral.seq (H L').F)) :
    BasedMap (V D y L).F e.F :=
  let m := g.seq ((H L').realize.restrict e.neutral)
  m.toMap.based (m.tiso.copyEnds rfl e.strong.neutral_seq)

theorem out_cut {X} (g : BasedMap (V D y L).F (e.neutral.seq (H L').F))
    (p : ((V D y L).bundle X).Cut) :
    (out e g).cut p = (H L').realize.cut (g.cut p) :=
  g.seq_cut ((H L').realize.restrict e.neutral).toBasedAddMap p

structure ActiveTarget (D : Family T) (L : T.Level) (e : T.Active y) [e.Valid] : Prop where
  valid : e.tower.Valid
  exit : ∃ g : BasedMap (V D y L).F (e.neutral.seq (H (L.map e.base e.m)).F), Exit e g
  strong {g : BasedMap (V D y L).F (e.neutral.seq (H (L.map e.base e.m)).F)}
    (hg : Exit e g) (δ : e.Diagonal) [δ.Good] : g.Strong
  tap {f : BasedMap (H L).F (V D y L).F}
    {g : BasedMap (V D y L).F (e.neutral.seq (H (L.map e.base e.m)).F)}
    (hf : Entrance y f.toBasedTMap) (hg : Exit e g)
    {X : B.R.N} (p : L.D.sub.sys.pred X) :
    (H (L.map e.base e.m)).realize.cut ((f.seq g).cut ((H L).cut p)) = e.strong.wireEmb p.val
  compare {f : BasedMap (H L).F (V D y L).F}
    {g : BasedMap (V D y L).F (e.neutral.seq (H (L.map e.base e.m)).F)}
    (hf : Entrance y f.toBasedTMap) (hg : Exit e g) :
    Nonempty (((H L).realize.seq e.strong.neutralBased).Iso (run e f g).toBasedTMap)

/-- Access to one untwisted vertical category. -/
structure Doors (D : Family T) (y : J) (L : T.Level) : Prop where
  generates : (V D y L).F.FormGenerates false
  active : ∃ f : BasedMap (H L).F (V D y L).F, Entrance y f.toBasedTMap ∧ f.Strong
  inactive (j : J) (hj : y ≠ j) :
    ∃ f : BasedTMap (H L).F (V D y L).F,
      Entrance j f ∧
      (∀ X, (V D y L).R.rank (f.g X) = (H L).R.rank X) ∧
      (∀ X, NeutralObj (f.c X)) ∧
      ∀ A p, (f.bundle A).Clear (f.g.sub p)
  target (e : T.Active y) [e.Valid] : ActiveTarget D L e

def Access (D : Family T) : Prop :=
  ∀ {J : Type} [Finite J] (y : J) (L), Doors D y L

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
