module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
public import OAI.NumberTheory.Langlands.TensorMeasured
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Points of coherent arithmetic categories

See Definition fc:orb:point (Paper 2). This is the spectrum used at any one horizontal
level, also useful for other arithmetic categories `R`.

* `PointFunctor R` includes data of the target category. We work with small categories
  in universe 0. Representatives include an `Abel` model for the target.
* `Point R` is the space of points (only object ranks) with pointwise order, pointwise
  topology. `x X` is the coordinate at coherent object `X`.
* `x.rep` is a representative point functor. We make no naturality assumptions on this
  choice.
* `PointTest R` tests from Definition fc:orb:response.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

/-- Point functor, including target tensor rank category `D`. -/
structure PointFunctor (R : Arith) where
  D : Ac.{0}
  [abel : Abel D]
  [qlinear : QLinear D]
  [tensor : Tensor D]
  [measured : Measured D]
  [compatible : TensorMeasured D]
  F : TFun R.C D
  rightExact : F.toAF.RightExact
  rank_bundle (X : R.C) [IsBundle X] : len D (F X) = R.rk X

namespace PointFunctor
attribute [instance] abel qlinear tensor measured compatible
end PointFunctor

/-- Point, determined by values on objects. -/
structure Point (R : Arith) where
  coord : R.C → ℝ
  isPoint : ∃ P : PointFunctor R, ∀ X, len P.D (P.F X) = coord X

variable {R : Arith}

namespace Point

instance : CoeFun (Point R) (fun _ => R.C → ℝ) := ⟨Point.coord⟩

@[ext] theorem ext {x y : Point R} (h : ∀ X, x X = y X) : x = y := by
  cases x; cases y
  congr
  exact funext h

theorem coord_injective : Function.Injective (coord (R := R)) :=
  fun _ _ h => ext (congrFun h)

instance : PartialOrder (Point R) := .lift coord coord_injective

theorem le_iff {x y : Point R} : x ≤ y ↔ ∀ X, x X ≤ y X := Iff.rfl

open Topology

instance : TopologicalSpace (Point R) := .induced coord inferInstance

theorem embedding : IsEmbedding (coord (R := R)) := ⟨⟨rfl⟩, coord_injective⟩

instance : T2Space (Point R) := embedding.t2Space

theorem continuous_iff {A : Type*} [TopologicalSpace A] {f : A → Point R} :
    Continuous f ↔ ∀ X, Continuous fun a => f a X :=
  embedding.continuous_iff.trans continuous_pi_iff

@[fun_prop] theorem continuous_apply (X : R.C) : Continuous fun x : Point R => x X :=
  continuous_iff.mp continuous_id X

/-- Arbitrarily chosen representative. -/
def rep (x : Point R) : PointFunctor R := x.isPoint.choose

theorem len_rep (x : Point R) (X : R.C) :
    len x.rep.D (x.rep.F X) = x X := x.isPoint.choose_spec X

theorem nonneg (x : Point R) (X : R.C) : 0 ≤ x X := by
  rw [← len_rep]; exact (len _).nonneg _

-- Intentionally not simp to avoid IsBundle searches in generic goals
theorem apply_bundle (x : Point R) (X : R.C) [IsBundle X] : x X = R.rk X :=
  (len_rep ..).symm.trans (x.rep.rank_bundle X)

/-- Rank of an arrow specialized at the point, computed by cokernel ranks. -/
def arrow (x : Point R) {X Y : R.C} (f : Mor X Y) : ℝ :=
  x Y - x f.range.quot

/-- Whether this is the generic point, i.e., ordinary rank. -/
def IsGeneric (x : Point R) : Prop := ∀ X, x X = R.rk X

end Point

namespace PointFunctor

variable (P : PointFunctor R)

/-- Point represented by a point functor. -/
def point : Point R where
  coord X := len P.D (P.F X)
  isPoint := ⟨P, fun _ => rfl⟩

theorem point_apply (X : R.C) : P.point X = len P.D (P.F X) := rfl

/-- Specialization of a *rational* cut, image of its saturation in the specialized bundle. -/
def sp (A : R.Bundle) (U : A.Cut) : Sb (P.F A.obj) := P.F.toAF.sub (A.sat U)

end PointFunctor

namespace Point

variable (x : Point R)

@[simp] theorem rep_point : x.rep.point = x := ext (len_rep x)

/-- The code specializes to this clear cut. Use on a neutral bundle and rational input. -/
def ClearCut (A : R.Bundle) (U V : A.Cut) : Prop :=
  A.Clear V ∧ x.rep.sp A U = x.rep.sp A V

/-- Clarity on the neutral wire `A`: all codes there specialize to clear cuts. -/
def ClearAt (A : R.Bundle) : Prop :=
  ∀ U : A.Cut, A.Rational U → ∃ V : A.Cut, x.ClearCut A U V

/-- Clear specialization on a neutral bundle at a point with `ClearAt`, for rational input. -/
def clearSp (A : R.Bundle) (U : A.Cut) : A.Cut :=
  open Classical in if h : ∃ V, x.ClearCut A U V then h.choose else ⊥

theorem ClearAt.clearSp {x : Point R} {A : R.Bundle} (h : x.ClearAt A)
    {U : A.Cut} (hU : A.Rational U) : x.ClearCut A U (x.clearSp A U) := by
  rw [Point.clearSp, dite_eq_left (h U hU)]
  exact (h U hU).choose_spec

end Point

/-- A test by a bundle arrow; the target has positive rank. -/
structure PointTest (R : Arith) where
  src : R.Bundle
  tgt : R.Bundle
  f : Mor src.obj tgt.obj
  pos : 0 < R.rk tgt.obj

namespace PointTest

variable (t : PointTest R)

/-- Response using object values `a`, e.g., ranks through a grade.
For structure on responses we typically require `a` to arise from rank
after a right exact functor and to be positive on bundles of positive rank. -/
def via (a : R.C → ℝ) : ℝ :=
  (a t.tgt.obj - a t.f.range.quot) / a t.tgt.obj

/-- Response at a point. -/
def resp (x : Point R) : ℝ := t.via x

theorem resp_eq (x : Point R) : t.resp x = x.arrow t.f / R.rk t.tgt.obj := by
  change x.arrow t.f / x t.tgt.obj = _
  rw [x.apply_bundle t.tgt.obj]

@[fun_prop] theorem continuous_resp : Continuous t.resp := by
  simp only [show t.resp = _ from funext (resp_eq t), Point.arrow]
  exact ((Point.continuous_apply _).sub (Point.continuous_apply _)).div_const _

end PointTest

end OAI.NumberTheory.Langlands.FundamentalCurve
