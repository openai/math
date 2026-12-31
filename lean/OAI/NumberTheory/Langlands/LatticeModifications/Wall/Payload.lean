module

public import OAI.NumberTheory.Langlands.AG.TopAPI
public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.Cup.Stage
public import OAI.NumberTheory.Langlands.AG.AbsBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallAngle
public import OAI.NumberTheory.Langlands.LatticeModifications.Residual

/-!
# Fixed fibre and product water

A Payload is the reference proper space over the ground field and absolute
orientation whose product with the raw/excursion orientation will determine
our currents. Whether any group action is involved is completely orthogonal.
At nominal calibration we make a comparison to lines coming from a Pier:
an equivariant product presentation over the raw base. Even there we don't
ask for an action on the fibre.

No validity properties built into the definitions.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

section

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]

/-- Fixed fibre, with its orientation. -/
structure Payload (k : Type) [Field k] [ChowBM k] [Biv (Space k)] where
  space : Space k
  dim : ℕ
  op : AbsOp space

variable [ChartChow k] [Good (pt k)]

/-- Proper perfected space with a graded effective orientation.
The nonnegativity field uses the chosen top coefficient. -/
structure Payload.Valid (P : Payload k) : Prop where
  pqp : PerfectQP P.space
  proper : PQPProper (toPt P.space)
  dim : DimLE P.space P.dim
  degree : P.op.HasDegree (-(P.dim : ℤ))
  effective (x) : HasDim x P.dim → 0 ≤ topCoeff _ x (P.op.eval (ptClass _))

/-- The cycle of an absolute operation, when it works (use at matching degree
on a PQP space). -/
def waterOf {X : Space k} (α : AbsOp X) (n : ℤ) : ECy X n :=
  Classical.epsilon (fun z => ECy.eval (𝟙 _) z = α.eval (ptClass _))

end

namespace Payload

variable {R : Roster} {S : Shape R} [ChowBM R.k] [Biv (Space R.k)]

/-- Equivariant stage over the raw atlas, equipped with a map to the fixed fibre. -/
structure Pier (P : Payload R.k) (S : Shape R) (l : ℕ) where
  space : Space R.k
  gd : GD space
  base : space ⟶ S.atlas l
  actor : GD.Map gd (S.gd l) base
  view : space ⟶ P.space

namespace Pier

variable {P : Payload R.k} {l : ℕ} (Y : P.Pier S l)

structure Valid : Prop where
  rect : Rect Y.base Y.view
  cart : Cup.Cart Y.actor

variable [ChartChow R.k] [Orientation R.k] [Good (pt R.k)]

/-- Nominal top product cycle.
Use at nonzero level on a valid Pier. -/
def water : ECy Y.space (S.overhead l + ((S.dim + P.dim : ℕ) : ℤ)) := by
  classical
  exact if hl : NeZero l then
    if h : Rect Y.base Y.view then waterOf (boxOp h (S.atlasOp l) P.op) _
    else 0
  else 0

lemma water_def [NeZero l] (h : Rect Y.base Y.view) :
    Y.water = waterOf (boxOp h (S.atlasOp l) P.op) (S.overhead l + ((S.dim + P.dim : ℕ) : ℤ)) := by
  simp [water, h, show NeZero l from inferInstance]

end Pier
end Payload
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
