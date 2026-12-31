module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Restriction of points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith}

/-- Sufficient condition on tensor functors to induce a restriction of points. -/
structure IsPointMap (F : TFun R.C S.C) : Prop where
  rightExact : F.toAF.RightExact
  bundle (X : R.C) [IsBundle X] : IsBundle (F X)
  rk (X : R.C) [IsBundle X] : S.rk (F X) = R.rk X

private theorem rk_map (m : Map R S) (X : R.C) :
    S.rk (m.c X) = R.rk X := by
  exact (S.rank_iso (m.fiber.app X)).trans (m.rank_eq _)

theorem isPointMap (m : Map R S) : IsPointMap m.cT where
  rightExact := m.exactC.rightExact
  bundle _ _ := m.isBundle
  rk X _ := rk_map m X

/-- Precomposition with a tensor functor. -/
def PointFunctor.precomp (Q : PointFunctor S) {F : TFun R.C S.C} (h : IsPointMap F) :
    PointFunctor R where
  D := Q.D
  F := F.seq Q.F
  rightExact := by exact AF.RightExact.seq h.rightExact Q.rightExact
  rank_bundle X _ := by
    have := h.bundle X
    exact (Q.rank_bundle (F X)).trans (h.rk X)

/-- Restrict a point functor. -/
abbrev PointFunctor.restrict (Q : PointFunctor S) (m : Map R S) : PointFunctor R :=
  Q.precomp (isPointMap m)

namespace Point

variable {F : TFun R.C S.C} (h : IsPointMap F) (m : Map R S) (x : Point S)

/-- Precompose a point with a tensor functor. -/
def precomp (h : IsPointMap F) (x : Point S) : Point R where
  coord X := x (F X)
  isPoint := ⟨x.rep.precomp h, fun X => x.len_rep (F X)⟩

@[simp] theorem precomp_apply (X : R.C) : precomp h x X = x (F X) := rfl

@[fun_prop] theorem continuous_precomp : Continuous (precomp h) :=
  continuous_iff.mpr fun X => continuous_apply (F X)

theorem monotone_precomp : Monotone (precomp h) :=
  fun _ _ w X => w (F X)

/-- Restrict a point along an arithmetic map. -/
def restrict (m : Map R S) : Point S → Point R := precomp (isPointMap m)

@[simp] theorem restrict_apply (X : R.C) : restrict m x X = x (m.c X) := rfl

@[fun_prop] theorem continuous_restrict : Continuous (restrict m) := continuous_precomp _

theorem monotone_restrict : Monotone (restrict m) := monotone_precomp _

theorem IsGeneric.restrict {x : Point S} (hx : x.IsGeneric) : (x.restrict m).IsGeneric :=
  fun X => (hx (m.c X)).trans (rk_map m X)

end Point

namespace PointFunctor

variable (Q : PointFunctor S)

theorem point_precomp {F : TFun R.C S.C} (h : IsPointMap F) :
    (Q.precomp h).point = Q.point.precomp h := rfl

theorem point_restrict (m : Map R S) :
    (Q.restrict m).point = Q.point.restrict m := rfl

end PointFunctor

end OAI.NumberTheory.Langlands.FundamentalCurve
