module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Unary
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Mosaic
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Pad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# The desired detector geometry takes flashes on any two of the viewing axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED ArithmeticIntersections Arith Scope FundamentalCurve Tower
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {n : ℕ} (M : Mosaic T n)

abbrev apex (T : Tower B) : T.Level := .full

/-- A color paint on one axis compatible with the unary geometry. -/
structure Stand (i : Fin n) where
  R : Arith
  coherent : R.Coherent
  P : M.S.Paint R
  gray : P.Gray
  hue {X} (p : M.S.Cut X) : P.hue p = T.d i (M.out p)
  x : Port (tint (apex T)) P
  pose {X} (p : T.unary.pred X) :
    M.out (x.j.cut (((apex T).horiz false).emb p)) = T.axis i p

variable [Division] [Algebra K0 B.k]
  [Forms.Points B.k] [Forms.Points.FramesAPI B.k]

def Glint (i j : Fin n) : Prop :=
  ∃ (a : Stand M i) (b : Stand M j),
    Flashes (enamel B) (album (apex T)) a.x b.x

def Glows (T : Tower B) : Prop :=
  ∀ {n} (M : Mosaic T n) (i j : Fin n), i ≠ j → Glint M i j

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
