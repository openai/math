module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointRestrict
public import OAI.NumberTheory.Langlands.TFun.EquivBack
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Generic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
public import OAI.NumberTheory.Langlands.EquivExact

/-! Tensor equivalence preserves spectrum and gauges. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Set
open scoped Ac

variable {R S : Arith}

/-- Equivalence of coherent tensor categories preserving rank and degree. -/
structure WindowEquiv (F : TFun R.C S.C) : Prop where
  equiv : F.toAF.IsEquiv
  rank (X) : S.rk (F X) = R.rk X
  degree (X) : S.deg (F X) = R.deg X

namespace WindowEquiv

variable {F : TFun R.C S.C} (h : WindowEquiv F)

abbrev back : TFun S.C R.C := F.inverse h.equiv

def ε (Y) : IsoA (F (h.back Y)) Y := h.equiv.equiv.counit.app Y

def η (X) : IsoA (h.back (F X)) X := (h.equiv.equiv.unit.app X).symm

theorem symm : WindowEquiv h.back where
  equiv := h.equiv.equiv.symm.isEquiv
  rank Y := (h.rank _).symm.trans (S.rk_iso (h.ε Y))
  degree Y := (h.degree _).symm.trans (S.deg_iso (h.ε Y))

include h

theorem torsion (X) : IsTorsion (F X) ↔ IsTorsion X := by
  rw [← S.rk_eq_zero, h.rank, R.rk_eq_zero]

theorem bundle (X) [IsBundle X] : IsBundle (F X) := by
  refine isBundle_iff.mpr (fun U hU => ?_)
  obtain ⟨V,rfl⟩ := h.equiv.sub_surjective U
  let e := (h.equiv.exact.leftExact.objComp_isIso V).iso
  have hv : IsTorsion V.obj := (h.torsion _).mp (.of_iso e)
  exact S.deg_eq_zero.mp ((S.deg_iso e).symm.trans ((h.degree _).trans
    (R.deg_eq_zero.mpr (R.isZero_bundle_torsion))))

theorem isPointMap : IsPointMap F where
  rightExact := h.equiv.exact.rightExact
  bundle := h.bundle
  rk X _ := h.rank X

def points : Point S ≃ₜ Point R where
  toFun := Point.precomp h.isPointMap
  invFun := Point.precomp h.symm.isPointMap
  left_inv x := Point.ext (fun Y => x.iso (h.ε Y))
  right_inv x := Point.ext (fun X => x.iso (h.η X))
  continuous_toFun := Point.continuous_precomp _
  continuous_invFun := Point.continuous_precomp _

theorem point (x : Point S) (X) : h.points x X = x (F X) := rfl

theorem generic : h.points (Point.generic S) = Point.generic R :=
  Point.ext (fun X => h.rank X)

@[implicit_reducible] def pushBundle (B : R.Bundle) : S.Bundle :=
  let _ := h.bundle B.obj
  .of (F B.obj)

theorem rank_pushBundle (B) : (h.pushBundle B).rank = B.rank :=
  (h.rank B.obj).trans (R.rank_iso B.iso)

@[implicit_reducible] def pushGauge (g : Gauge R) : Gauge S where
  B := h.pushBundle g.B
  U := F.sub g.U
  pos := g.pos.trans_eq (h.rank_pushBundle _).symm
  torsion := by
    have := (h.torsion _).mpr g.torsion
    exact .of_iso (h.equiv.exact.rightExact.quotComp_isIso g.U).iso

def quot (g) : IsoA (F g.U.quot) (h.pushGauge g).U.quot :=
  (h.equiv.exact.rightExact.quotComp_isIso g.U).iso.symm

end WindowEquiv
end OAI.NumberTheory.Langlands.FundamentalCurve
