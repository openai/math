module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wire
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
import OAI.NumberTheory.Langlands.LWireBasic

/-!
# Lifting endomorphisms off horizontal wires
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

public abbrev wireEnd (X : B.R.NG) :=
  L.H.End L.scalarHom (L.wire X).gen

variable [SecondCountableTopology T.K]

public theorem tr_liftArrow (z : L.Z) {X Y : B.R.NG} (f) :
    L.wires.tr z (L.liftArrow (X := X) (Y := Y) f) =
      L.liftArrow ((L.D.translate false z).arrow f) := by
  change L.arrowTr _ _ = _
  unfold arrowTr
  rw [L.down_liftArrow]

variable [L.CoreScores] [L.Running]

public def liftEnd (X : B.R.NG) : L.wireEnd X →ₐ[B.k] L.wires.End X where
  toFun f := KEnd.hom.symm (L.liftArrow (KEnd.hom f))
  map_one' := KEnd.hom.injective (L.liftArrow_aid X)
  map_zero' := KEnd.hom.injective L.liftArrow_zero
  map_mul' _ _ := KEnd.hom.injective (L.liftArrow_seq _ _)
  map_add' _ _ := KEnd.hom.injective (L.liftArrow_add _ _)
  commutes' a := by
    apply KEnd.hom.injective
    rw [KEnd.hom_algebraMap, KEnd.hom.apply_symm_apply, KEnd.hom_algebraMap]
    exact L.liftArrow_genericScalar X a

variable {X : B.R.NG}

public theorem hom_liftEnd (f : L.wireEnd X) :
    KEnd.hom (L.liftEnd X f) = L.liftArrow (KEnd.hom f) :=
  by simp [liftEnd]

public theorem liftEnd_injective : Function.Injective (L.liftEnd X) := by
  intro _ _ h
  apply KEnd.hom.injective
  apply L.liftArrow_injective
  rw [← L.hom_liftEnd, ← L.hom_liftEnd,h]

public theorem strict_liftEnd (f : L.wireEnd X) :
    L.wires.Strict (KEnd.hom (L.liftEnd X f)) ↔
      (L.wire X).Strict (L.wire X) (KEnd.hom f) :=
  L.strict_liftArrow _

public theorem rat_liftEnd (f : L.wireEnd X) :
    L.wires.rat (KEnd.hom (L.liftEnd X f)) ↔
      (L.wire X).Rat (L.wire X) (KEnd.hom f) :=
  L.wireRat_liftArrow _

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
