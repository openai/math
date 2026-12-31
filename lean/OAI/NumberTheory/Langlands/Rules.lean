module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrdersCurve
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Brackets
public import OAI.NumberTheory.Langlands.FundamentalCurve.Context.ContextShift

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Relax

/-! # API for order comparison on the curve -/

@[expose] public section

noncomputable section

open CategoryTheory OAI.NumberTheory.Langlands.FundamentalCurve.Sites
open scoped CompactlySupported

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

namespace Orders

variable {k : Type} [CommRing k] {D : Display k}
variable {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]

structure OK (L : Orders D P) : Prop where
  law : L.Law
  gates : L.Gates
  brackets : L.Brackets

end Orders

namespace Permission

variable {Z : Type} [TopologicalSpace Z]
variable (Z) (Y : Type) [TopologicalSpace Y]

/-- Unary profiles as profiles on the one-fold power. -/
def unaryEquiv : C_c(Y, ℝ) ≃ₗ[ℝ] (single Z).Dvs Y where
  __ := (single Z).unary Y 0
  invFun p := p.1 0
  left_inv f := show ((single Z).unary Y 0 f).1 0 = f by simp
  right_inv p := by
    apply Prod.ext
    · funext i
      obtain rfl : i = 0 := Subsingleton.elim ..
      change ((single Z).unary Y 0 (p.1 0)).1 0 = _
      simp
    · funext i
      exact isEmptyElim (α := PairIdx 1) i

lemma unaryEquiv_apply (p) : unaryEquiv Z Y p = (single Z).unary Y 0 p := rfl

lemma unaryEquiv_symm_apply (p) : (unaryEquiv Z Y).symm p = p.1 0 := rfl

end Permission

end OAI.NumberTheory.Langlands.HeckeLFunctions

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context HeckeLFunctions Permission


variable {k : Type} [Field k] {G : Ground} [ContinuousConstSMul G.Z G.Pt]
variable (g : Game G k) {A : Arena G} (s : Scores A g.R)

/-- Order comparison on X. -/
structure SingleOrderRules : Prop where
  xOK : (g.xOrders s).OK
  xTurn (z : G.Z) :
    (g.xOrders s).Comparable (g.xOrders s)
      (g.diagram.map (Context.shift _ z)) (G.turn z)

/-- Order comparison on the curve; separately use `G.DivPull` for the marker formulas. -/
structure OrderRules : Prop extends g.SingleOrderRules s where
  yOK (res sep) : (g.yOrders res s sep).OK
  yTurn (res sep) (z : G.Z) :
    (g.yOrders res s sep).Comparable (g.yOrders res s sep)
      ((g.curve res).sub sep (Context.shift _ z)) (G.turn z)
  yEval (res) :
    (g.xOrders s).Comparable (g.yOrders res s false) ((g.curve res).eval _) LinearMap.id
  yQuot (res) :
    (g.yOrders res s true).Comparable (g.yOrders res s false)
      ((g.curve res).quot _) LinearMap.id
  yRelax (sep) :
    (g.yOrders false s sep).Comparable (g.yOrders true s sep)
      (g.relaxStage sep _) LinearMap.id
  powerFracs (res sep P i) : (g.powerMarking res s sep P i).Fracs
  powerOK (res sep P) : (g.powerOrders res s sep P).OK
  powerSub (res sep) {P Q : Permission G.Z} (f : P ⟶ Q) :
    (g.powerOrders res s sep Q).Comparable (g.powerOrders res s sep P)
      ((g.curve res).sub sep f.sub) (G.divPull f)
  powerQuot (res P) :
    (g.powerOrders res s true P).Comparable (g.powerOrders res s false P)
      ((g.curve res).quot _) LinearMap.id
  powerRelax (sep P) :
    (g.powerOrders false s sep P).Comparable (g.powerOrders true s sep P)
      (g.relaxStage sep _) LinearMap.id

  powerCoord (res sep P i) :
    (g.yOrders res s sep).Comparable (g.powerOrders res s sep P)
      ((g.curve res).sub sep (coord P.ctx i).toOne) (P.unary G.Pt i)
  powerOne (res sep) :
    (g.yOrders res s sep).Comparable (g.powerOrders res s sep (Permission.single G.Z))
      (DisplayMap.id _) (unaryEquiv G.Z G.Pt).toLinearMap
  powerOneSymm (res sep) :
    (g.powerOrders res s sep (Permission.single G.Z)).Comparable (g.yOrders res s sep)
      (DisplayMap.id _) (unaryEquiv G.Z G.Pt).symm.toLinearMap

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
