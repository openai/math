module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Witness
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.SceneMaps

/-!
# Statement of the vertical category theorem
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor]

/-- The choices of vertical categories across the tower and for
finite sets of horizontal axes. -/
structure Family (T : Tower B) where
  cat : ∀ {J : Type} [Finite J] (y : J) (L : T.Level) (a : Mode), Scene y L a

variable {T : Tower B} (D : Family T)

structure Family.Local {J : Type} [Finite J] (y : J) (L : T.Level) (a : Mode) : Prop where
  good : (D.cat y L a).Good
  witness {e : T.Active y} [e.Valid] (d : e.Diagonal) [d.Good] :
    ∃ f, (D.cat y L a).Witness d f
  rigid : (D.cat y L a).Rigid
  descends : (D.cat y L a).Descends
  fixed : (D.cat y L a).VerticalFixed

/-- The vertical categories have all asserted properties of `fc:axes:surface`.
-/
structure Family.Good : Prop where
  scene {J : Type} [Finite J] (y : J) (L : T.Level) (a : Mode) : D.Local y L a
  places {J : Type} [Finite J] (y : J) (L : T.Level) : (D.cat y L .all).Places
  lifts {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
    {L M : T.Level} {a b : Mode} (hl : L ≤ M) (ha : a ≤ b) (m : Move T x y) :
    (D.cat x L a).Lifts (D.cat y M b) hl ha m
  opens {J : Type} [Finite J] (y : J) (L : T.Level) (a b : Mode) :
    (D.cat y L a).Opens (D.cat y L b)
  common {J : Type} [Finite J] (y : J) (L : T.Level) :
    (D.cat y L .loss).Common (D.cat y L .all)

/-- Vertical categories as above exist. Including actual
realizations: in valid active realizations with good diagonal,
which likewise exist. -/
def SurfaceTheorem (T : Tower B) : Prop :=
  (∃ D : Family T, D.Good) ∧
  ∀ {J : Type} [Finite J] (y : J), ∃ (e : T.Active y) (d : e.Diagonal), e.Valid ∧ d.Good

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
